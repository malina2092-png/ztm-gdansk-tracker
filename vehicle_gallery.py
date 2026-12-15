"""Moderated vehicle photo gallery for Transportie.

Images are stored in a public Supabase Storage bucket; metadata and moderation
state are stored in the owner's protected app_metadata. Only approved images
are exposed by the public vehicle endpoint.
"""
import asyncio
import re
import uuid
from datetime import datetime, timezone
from urllib.parse import quote

import httpx
from fastapi import APIRouter, File, Form, Header, UploadFile
from fastapi.responses import JSONResponse

router = APIRouter()
BUCKET = "transportie-vehicle-gallery"
MAX_IMAGE_BYTES = 8 * 1024 * 1024
_gallery_lock = asyncio.Lock()
_ALLOWED = {
    "image/jpeg": (".jpg", lambda b: b.startswith(b"\xff\xd8\xff")),
    "image/png": (".png", lambda b: b.startswith(b"\x89PNG\r\n\x1a\n")),
    "image/webp": (".webp", lambda b: len(b) > 12 and b[:4] == b"RIFF" and b[8:12] == b"WEBP"),
}


def _error(status, message):
    return JSONResponse(status_code=status, content={"message": message})


async def _owner_and_headers(main, client):
    if not main.SUPABASE_URL or not main.SUPABASE_SERVICE_ROLE_KEY or not main.OWNER_USERNAME:
        raise RuntimeError("Brak konfiguracji SUPABASE_SERVICE_ROLE_KEY lub OWNER_USERNAME w Render.")
    return await main._gdynia_fleet_owner_record(client)


async def _read_gallery(main, client):
    owner, headers = await _owner_and_headers(main, client)
    metadata = owner.get("app_metadata") or {}
    rows = metadata.get("transportie_vehicle_gallery", [])
    return owner, headers, rows if isinstance(rows, list) else []


async def _save_gallery(main, client, owner, headers, rows):
    metadata = dict(owner.get("app_metadata") or {})
    metadata["transportie_vehicle_gallery"] = rows
    response = await client.put(
        main.SUPABASE_URL + "/auth/v1/admin/users/" + str(owner["id"]),
        headers={**headers, "Content-Type": "application/json"},
        json={"app_metadata": metadata},
    )
    response.raise_for_status()


async def _ensure_bucket(main, client, headers):
    response = await client.post(
        main.SUPABASE_URL + "/storage/v1/bucket",
        headers={**headers, "Content-Type": "application/json"},
        json={"id": BUCKET, "name": BUCKET, "public": True, "file_size_limit": MAX_IMAGE_BYTES,
              "allowed_mime_types": list(_ALLOWED)},
    )
    if response.status_code not in (200, 201, 409):
        # Supabase may report an existing bucket as 400 on older Storage versions.
        if response.status_code != 400 or "exist" not in response.text.lower():
            response.raise_for_status()


async def _require_gallery_admin(main, authorization):
    user = await main.get_authenticated_user(authorization)
    metadata = user.get("user_metadata") or {}
    username = str(metadata.get("username", "")).strip().lower()
    role = str((user.get("app_metadata") or {}).get("transportie_role", "user")).strip().lower()
    if username != main.OWNER_USERNAME.strip().lower() and role != "admin":
        raise PermissionError("Akceptowanie zdjęć jest dostępne wyłącznie dla administratorów.")
    return user


@router.post("/api/gallery/upload")
async def upload_vehicle_photo(
    city: str = Form(...),
    vehicle_code: str = Form(...),
    caption: str = Form(""),
    photo: UploadFile = File(...),
    authorization: str = Header(default=""),
):
    import main
    try:
        user = await main.get_authenticated_user(authorization)
    except Exception as error:
        return _error(401, str(error) or "Zaloguj się, aby dodać zdjęcie.")
    city = str(city or "").strip().lower()
    vehicle_code = str(vehicle_code or "").strip()
    caption = str(caption or "").strip()
    if city not in ("gdansk", "gdynia"):
        return _error(400, "Wybierz Gdańsk lub Gdynię.")
    if not re.fullmatch(r"[A-Za-z0-9_-]{1,24}", vehicle_code):
        return _error(400, "Podaj prawidłowy numer taborowy.")
    if len(caption) > 240:
        return _error(400, "Opis może mieć maksymalnie 240 znaków.")
    mime = (photo.content_type or "").lower().strip()
    if mime not in _ALLOWED:
        return _error(415, "Dozwolone są zdjęcia JPG, PNG i WebP.")
    content = await photo.read(MAX_IMAGE_BYTES + 1)
    if not content or len(content) > MAX_IMAGE_BYTES:
        return _error(413, "Zdjęcie musi mieć maksymalnie 8 MB.")
    extension, validator = _ALLOWED[mime]
    if not validator(content):
        return _error(415, "Plik nie jest prawidłowym obrazem w wybranym formacie.")
    username = str((user.get("user_metadata") or {}).get("username") or "użytkownik")[:24]
    photo_id = str(uuid.uuid4())
    path = city + "/" + vehicle_code + "/" + photo_id + extension
    try:
        async with httpx.AsyncClient(timeout=35) as client:
            owner, headers, rows = await _read_gallery(main, client)
            await _ensure_bucket(main, client, headers)
            upload = await client.post(
                main.SUPABASE_URL + "/storage/v1/object/" + BUCKET + "/" + quote(path, safe="/"),
                headers={**headers, "Content-Type": mime, "x-upsert": "false"},
                content=content,
            )
            upload.raise_for_status()
            record = {
                "id": photo_id, "city": city, "vehicleCode": vehicle_code,
                "path": path, "mimeType": mime,
                "url": main.SUPABASE_URL + "/storage/v1/object/public/" + BUCKET + "/" + quote(path, safe="/"),
                "caption": caption, "uploadedBy": username,
                "createdAt": datetime.now(timezone.utc).isoformat(),
                "status": "pending",
            }
            async with _gallery_lock:
                # Re-read under lock so simultaneous uploads do not overwrite each other.
                owner, headers, rows = await _read_gallery(main, client)
                if len(rows) >= 5000:
                    await client.delete(main.SUPABASE_URL + "/storage/v1/object/" + BUCKET + "/" + quote(path, safe="/"), headers=headers)
                    return _error(507, "Osiągnięto limit galerii.")
                rows.append(record)
                await _save_gallery(main, client, owner, headers, rows)
        return {"ok": True, "photo": {k: record[k] for k in ("id", "city", "vehicleCode", "caption", "status", "createdAt")}}
    except Exception as error:
        return _error(502, "Nie udało się zapisać zdjęcia w galerii: " + str(error)[:180])


@router.get("/api/gallery/vehicle/{city}/{vehicle_code}")
async def get_vehicle_gallery(city: str, vehicle_code: str):
    import main
    city = str(city or "").strip().lower()
    vehicle_code = str(vehicle_code or "").strip()
    if city not in ("gdansk", "gdynia") or not vehicle_code:
        return _error(400, "Nieprawidłowe miasto lub numer taborowy.")
    try:
        async with httpx.AsyncClient(timeout=18) as client:
            _, _, rows = await _read_gallery(main, client)
        photos = [
            {k: row.get(k) for k in ("id", "city", "vehicleCode", "url", "caption", "uploadedBy", "createdAt")}
            for row in rows
            if isinstance(row, dict) and row.get("status") == "approved"
            and row.get("city") == city
            and str(row.get("vehicleCode", "")).casefold() == vehicle_code.casefold()
        ]
        photos.sort(key=lambda row: str(row.get("createdAt") or ""), reverse=True)
        return {"photos": photos, "count": len(photos)}
    except Exception as error:
        return _error(503, "Galeria jest chwilowo niedostępna: " + str(error)[:150])


@router.get("/api/admin/gallery")
async def admin_gallery_queue(status: str = "pending", authorization: str = Header(default="")):
    import main
    try:
        await _require_gallery_admin(main, authorization)
    except PermissionError as error:
        return _error(403, str(error))
    except Exception as error:
        return _error(401, str(error))
    if status not in ("pending", "approved", "rejected"):
        return _error(400, "Nieprawidłowy status galerii.")
    try:
        async with httpx.AsyncClient(timeout=18) as client:
            _, _, rows = await _read_gallery(main, client)
        photos = [row for row in rows if isinstance(row, dict) and row.get("status") == status]
        photos.sort(key=lambda row: str(row.get("createdAt") or ""), reverse=True)
        return {"photos": photos, "count": len(photos)}
    except Exception as error:
        return _error(503, "Nie udało się pobrać kolejki galerii: " + str(error)[:150])


@router.get("/api/gallery/admin-access")
async def gallery_admin_access(authorization: str = Header(default="")):
    import main
    try:
        await _require_gallery_admin(main, authorization)
        return {"can_moderate": True}
    except Exception:
        return {"can_moderate": False}


@router.post("/api/admin/gallery/{photo_id}/{action}")
async def moderate_vehicle_photo(photo_id: str, action: str, authorization: str = Header(default="")):
    import main
    try:
        await _require_gallery_admin(main, authorization)
    except PermissionError as error:
        return _error(403, str(error))
    except Exception as error:
        return _error(401, str(error))
    if action not in ("approve", "reject", "delete"):
        return _error(400, "Nieprawidłowa operacja.")
    try:
        async with _gallery_lock:
            async with httpx.AsyncClient(timeout=25) as client:
                owner, headers, rows = await _read_gallery(main, client)
                photo = next((row for row in rows if isinstance(row, dict) and row.get("id") == photo_id), None)
                if not photo:
                    return _error(404, "Nie znaleziono zdjęcia.")
                if action == "approve":
                    photo["status"] = "approved"
                    photo["approvedAt"] = datetime.now(timezone.utc).isoformat()
                    photo["approvedBy"] = str((await main.get_authenticated_user(authorization)).get("user_metadata", {}).get("username", "admin"))
                else:
                    if photo.get("path"):
                        delete = await client.delete(
                            main.SUPABASE_URL + "/storage/v1/object/" + BUCKET + "/" + quote(str(photo["path"]), safe="/"),
                            headers=headers,
                        )
                        if delete.status_code not in (200, 204, 404):
                            delete.raise_for_status()
                    rows = [row for row in rows if row.get("id") != photo_id]
                await _save_gallery(main, client, owner, headers, rows)
        return {"ok": True, "action": action}
    except Exception as error:
        return _error(502, "Nie udało się zmienić zdjęcia: " + str(error)[:160])
