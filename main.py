from fastapi import FastAPI, Header
from vehicle_gallery import router as vehicle_gallery_router
import json
from fastapi.responses import HTMLResponse, JSONResponse, Response
import httpx
import asyncio
import io
import struct
import zlib
import csv
import zipfile
import time
import os
import math
import re
import unicodedata
from datetime import datetime, timedelta
from zoneinfo import ZoneInfo
from html.parser import HTMLParser

app = FastAPI(
    title="Transportie",
    # Disable optional OpenTelemetry hooks: the deployed OpenTelemetry API
    # exposes a get_logger() signature incompatible with FastAPI telemetry.
    telemetry={"tracing": False, "metrics": False, "logs": False},
)
app.include_router(vehicle_gallery_router)

GPS_URL = "https://ckan2.multimediagdansk.pl/gpsPositions?v=2"
GTFS_RT_ALL_URL = "https://ckan2.multimediagdansk.pl/gtfs-rt"
GTFS_RT_TRIP_UPDATES_URL = "https://ckan2.multimediagdansk.pl/gtfs-rt?feed=tripUpdates"
GTFS_RT_VEHICLE_POSITIONS_URL = "https://ckan2.multimediagdansk.pl/gtfs-rt?feed=vehiclePositions"
VEHICLE_DB_URL = "https://files.cloudgdansk.pl/d/otwarte-dane/ztm/baza-pojazdow.json?v=2"
STOPS_URL = "https://ckan.multimediagdansk.pl/dataset/c24aa637-3619-4dc2-a171-a23eec8f2172/resource/4c4025f0-01bf-41f7-a39f-d156d201b82b/download/stops.json"
STOPS_GDANSK_URL = "https://ckan.multimediagdansk.pl/dataset/c24aa637-3619-4dc2-a171-a23eec8f2172/resource/d3e96eb6-25ad-4d6c-8651-b1eb39155945/download/stopsingdansk.json"
STOPS_IN_TRIPS_URL = "https://ckan.multimediagdansk.pl/dataset/c24aa637-3619-4dc2-a171-a23eec8f2172/resource/3115d29d-b763-4af5-93f6-763b835967d6/download/stopsintrips.json"
DEPARTURES_URL = "https://ckan2.multimediagdansk.pl/departures"
ANNOUNCEMENTS_URL = "https://files.cloudgdansk.pl/d/otwarte-dane/ztm/bsk.json?v=2"
SUPABASE_URL = os.getenv("SUPABASE_URL", "").rstrip("/")
# On Render plans with a low environment-variable limit, the existing
# SUPABASE_KEY may contain: publishable_key|service_role_key|owner_username
_supabase_parts = os.getenv("SUPABASE_KEY", "").split("|")
SUPABASE_KEY = _supabase_parts[0].strip() if _supabase_parts else ""
SUPABASE_SERVICE_ROLE_KEY = (
    _supabase_parts[1].strip()
    if len(_supabase_parts) > 1
    else os.getenv("SUPABASE_SERVICE_ROLE_KEY", "")
)
OWNER_USERNAME = (
    _supabase_parts[2].strip().lower()
    if len(_supabase_parts) > 2 and _supabase_parts[2].strip()
    else os.getenv("OWNER_USERNAME", "mallytransportie").strip().lower()
)
_stops_cache = []
_stops_loaded_at = 0
_gdansk_stops_cache = []
_gdansk_stops_loaded_at = 0
_gdansk_stops_lock = asyncio.Lock()
_stops_in_trips_cache = []
_stops_in_trips_loaded_at = 0
_stop_times_cache = {}
_vehicle_duty_schedule_cache = {}
_vehicle_db = {}
_vehicle_db_loaded_at = 0
_vehicle_db_refresh_lock = asyncio.Lock()
_vehicle_db_refresh_attempted_at = 0
# Today's live duty history, observed by the server (Europe/Warsaw).
_vehicle_sessions = {}
_vehicle_active_sessions = {}
_vehicle_sessions_day = None
_vehicle_sessions_restored_day = None
_stop_schedule_cache = {}
_line_schedule_cache = {}
_vehicle_duty_response_cache = {}
_vehicle_sessions_all_response_cache = None
_vehicle_sessions_all_response_loaded_at = 0
# Short-lived caches avoid repeating identical requests to slow ZTM endpoints.
_departures_cache = {}
# Share short-lived live GPS results between simultaneous API consumers.
_live_response_cache = None
_live_response_loaded_at = 0
_live_response_lock = asyncio.Lock()
_routes_cache = None
_routes_loaded_at = 0
_announcements_cache = None
_announcements_loaded_at = 0
_gtfs_feed_bytes = None
_gtfs_feed_loaded_at = 0
_gtfs_feed_lock = asyncio.Lock()

def _extract_fleet_rows(data):
    """Accept list and wrapped JSON shapes used by ZTM's fleet feed."""
    if isinstance(data, list):
        return [item for item in data if isinstance(item, dict)]
    if not isinstance(data, dict):
        return []
    queue = [data]
    while queue:
        node = queue.pop(0)
        if isinstance(node, list):
            rows = [item for item in node if isinstance(item, dict)]
            if rows and any(any(key in item for key in ("vehicleCode", "VehicleCode", "fleetNumber", "FleetNumber")) for item in rows):
                return rows
            queue.extend(item for item in node if isinstance(item, (dict, list)))
        elif isinstance(node, dict):
            for key in ("results", "vehicles", "Vehicles", "data", "items"):
                value = node.get(key)
                if isinstance(value, list):
                    rows = [item for item in value if isinstance(item, dict)]
                    if rows:
                        return rows
            queue.extend(value for value in node.values() if isinstance(value, (dict, list)))
    return []

async def _refresh_vehicle_db_background():
    """Refresh optional fleet metadata without delaying live GPS responses."""
    global _vehicle_db, _vehicle_db_loaded_at, _vehicle_db_refresh_attempted_at
    now = time.time()
    if now - _vehicle_db_loaded_at <= 3600:
        return
    if now - _vehicle_db_refresh_attempted_at < 300 or _vehicle_db_refresh_lock.locked():
        return
    async with _vehicle_db_refresh_lock:
        now = time.time()
        if now - _vehicle_db_loaded_at <= 3600 or now - _vehicle_db_refresh_attempted_at < 300:
            return
        _vehicle_db_refresh_attempted_at = now
        try:
            headers = {"Accept": "application/json", "User-Agent": "Transportie/1.0"}
            async with httpx.AsyncClient(
                timeout=httpx.Timeout(8.0, connect=3.0),
                follow_redirects=True,
                headers=headers,
            ) as client:
                response = await client.get(VEHICLE_DB_URL)
                response.raise_for_status()
                rows = _extract_fleet_rows(response.json())
            refreshed = {
                str(item.get("vehicleCode", item.get("VehicleCode",
                    item.get("fleetNumber", item.get("FleetNumber"))))): item
                for item in rows
                if isinstance(item, dict) and item.get("vehicleCode",
                    item.get("VehicleCode", item.get("fleetNumber",
                    item.get("FleetNumber")))) is not None
            }
            if refreshed:
                _vehicle_db = refreshed
                _vehicle_db_loaded_at = time.time()
        except Exception as error:
            print("[ZTM FLEET] Odświeżenie bazy taborowej nie powiodło się: " +
                  str(error)[:160])


# Keep a small rolling set of route timetables in RAM so the vehicle card, departures history and timetable panel reuse the same download.
# The public API returns wide records; only these fields are used by the app.
_STOP_TIMES_CACHE_MAX_ENTRIES = 12
_STOP_TIME_FIELDS = {
    "routeId", "route_id", "tripId", "trip_id", "stopId", "stop_id",
    "stopSequence", "stop_sequence", "departureTime", "departure_time",
    "arrivalTime", "arrival_time", "departure", "arrival", "time", "scheduledTime", "scheduled_time",
    "theoreticalTime", "theoretical_time", "estimatedTime", "estimated_time",
    "busServiceName", "bus_service_name", "vehicleService",
    "vehicle_service", "order", "noteDescription", "noteSymbol",
    "passenger", "onDemand", "isOnDemand", "requestStop", "request_stop",
    "stopOnRequest", "stop_on_request", "stopType", "stop_type",
    "pickupType", "pickup_type", "dropOffType", "drop_off_type",
}
_STOPS_IN_TRIPS_FIELDS = {
    "routeId", "route_id", "tripId", "trip_id", "stopId", "stop_id",
    "stopSequence", "stop_sequence", "passenger",
}
_STOPS_FIELDS = {
    "stopId", "stop_id", "id", "stopLat", "stop_lat", "lat", "latitude",
    "stopLon", "stop_lon", "lon", "longitude", "stopName", "stopDesc",
    "stop_name", "name", "subName", "stopCode", "stop_code",
    "onDemand", "isOnDemand", "requestStop", "request_stop",
    "stopOnRequest", "stop_on_request", "stopType", "stop_type",
    "noteSymbol", "noteDescription",
}


def _trim_records_in_place(records, allowed_fields):
    """Drop unused columns without retaining a second copy of large GTFS feeds."""
    if not isinstance(records, list):
        return []
    write_index = 0
    for row in records:
        if not isinstance(row, dict):
            continue
        for field in tuple(row):
            if field not in allowed_fields:
                row.pop(field, None)
        records[write_index] = row
        write_index += 1
    del records[write_index:]
    return records


def _is_on_demand_stop(record):
    """Read the request-stop flag from the actual timetable row when available."""
    if not isinstance(record, dict):
        return False
    boolean_fields = (
        "onDemand", "isOnDemand", "requestStop", "request_stop",
        "stopOnRequest", "stop_on_request",
    )
    for field in boolean_fields:
        value = record.get(field)
        if value is True or str(value).strip().lower() in ("1", "true", "yes", "tak"):
            return True
    text_fields = (
        "stopType", "stop_type", "noteSymbol", "noteDescription",
        "pickupType", "pickup_type", "dropOffType", "drop_off_type",
    )
    text = " ".join(str(record.get(field) or "").strip().lower() for field in text_fields)
    return any(marker in text for marker in (
        "n/ż", "n/z", "n-ż", "na żądanie", "na zadanie",
        "na wezwanie", "on demand", "on-demand", "request stop",
    ))


def _store_stop_times_cache(cache_key, records):
    """Keep a small rolling cache of compact ZTM route timetables.

    Keep only the newest configured route entry; records are trimmed to the
    fields used by the app to limit RAM use on the small Render worker.
    """
    records = _trim_records_in_place(records, _STOP_TIME_FIELDS)
    _stop_times_cache[cache_key] = {
        "loaded_at": time.time(),
        "records": records,
    }
    if len(_stop_times_cache) > _STOP_TIMES_CACHE_MAX_ENTRIES:
        oldest_keys = sorted(
            _stop_times_cache,
            key=lambda key: _stop_times_cache[key].get("loaded_at", 0)
        )[:-_STOP_TIMES_CACHE_MAX_ENTRIES]
        for old_key in oldest_keys:
            _stop_times_cache.pop(old_key, None)



@app.get("/icon.svg")
def transportie_icon_svg():
    # Keep the SVG endpoint compatible, while displaying the same finished PNG artwork.
    return Response(content=(
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 512 512">'
        '<image href="/transportie-icon.png" width="512" height="512"/>'
        '</svg>'
    ), media_type="image/svg+xml", headers={"Cache-Control":"public, max-age=86400"})

@app.get("/transportie-icon.png")
def transportie_icon_png():
    icon_path = os.path.join(os.path.dirname(__file__), "transportie-icon.png")
    with open(icon_path, "rb") as icon_file:
        return Response(content=icon_file.read(), media_type="image/png",
                        headers={"Cache-Control":"public, max-age=31536000, immutable"})

@app.get("/manifest.webmanifest")
def transportie_manifest():
    return JSONResponse({
        "name":"Transportie",
        "short_name":"Transportie",
        "start_url":"/",
        "scope":"/",
        "display":"standalone",
        "background_color":"#033919",
        "theme_color":"#033919",
        "icons":[
            {"src":"/transportie-icon.png?v=6","sizes":"180x180","type":"image/png","purpose":"any"}
        ]
    }, headers={"Cache-Control":"no-cache"})

@app.get("/apple-touch-icon.png")
def transportie_apple_icon():
    icon_path = os.path.join(os.path.dirname(__file__), "transportie-icon.png")
    with open(icon_path, "rb") as icon_file:
        return Response(content=icon_file.read(), media_type="image/png",
                        headers={"Cache-Control":"public, max-age=31536000, immutable"})


@app.get("/apple-touch-icon-precomposed.png")
def transportie_apple_icon_precomposed():
    icon_path = os.path.join(os.path.dirname(__file__), "transportie-icon.png")
    with open(icon_path, "rb") as icon_file:
        return Response(content=icon_file.read(), media_type="image/png",
                        headers={"Cache-Control":"public, max-age=31536000, immutable"})

@app.get("/favicon.ico")
def transportie_favicon():
    icon_path = os.path.join(os.path.dirname(__file__), "transportie-icon.png")
    with open(icon_path, "rb") as icon_file:
        return Response(content=icon_file.read(), media_type="image/png",
                        headers={"Cache-Control":"public, max-age=31536000, immutable"})


@app.get("/", response_class=HTMLResponse)
def home():
    return """
<!DOCTYPE html>
<html lang="pl">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1, maximum-scale=1, user-scalable=no, viewport-fit=cover">
<meta name="theme-color" content="#063d28">
<link rel="manifest" href="/manifest.webmanifest">
<link rel="icon" type="image/png" href="/favicon.ico?v=6">
<link rel="apple-touch-icon" sizes="180x180" href="/apple-touch-icon.png?v=6">
<meta name="apple-mobile-web-app-capable" content="yes">
<meta name="apple-mobile-web-app-status-bar-style" content="black-translucent">
<title>Transportie – mapa komunikacji miejskiej Gdańska</title>
<meta name="description" content="Śledź na żywo autobusy i tramwaje ZTM Gdańsk w Transportie.">
<meta property="og:type" content="website">
<meta property="og:title" content="Transportie – komunikacja miejska Gdańska">
<meta property="og:description" content="Mapa na żywo autobusów i tramwajów ZTM Gdańsk.">
<meta property="og:url" content="https://ztm-gdansk-tracker.onrender.com/">
<meta property="og:image" content="https://ztm-gdansk-tracker.onrender.com/transportie-icon.png?v=6">
<meta name="twitter:card" content="summary">
<link rel="stylesheet" href="https://unpkg.com/leaflet/dist/leaflet.css">
<style>
:root{--bg:#f4f7fb;--surface:rgba(255,255,255,.88);--ink:#17243a;--muted:#718096;--line:#e7edf5;--blue:#3978e8;--blue-soft:#eaf1ff;--shadow:0 12px 34px rgba(34,55,91,.08)}
*{box-sizing:border-box}\n#mapBrand{position:fixed;z-index:1500;top:13px;left:66px;padding:10px 14px;border:1px solid rgba(255,255,255,.9);border-radius:12px;background:rgba(255,255,255,.94);color:#17243a;font-size:15px;font-weight:850;letter-spacing:-.3px;box-shadow:0 5px 18px rgba(34,55,91,.12);backdrop-filter:blur(12px);pointer-events:none}
body{margin:0;background:radial-gradient(circle at 10% 0%,#e9f1ff 0,transparent 32%),var(--bg);color:var(--ink);font-family:Inter,-apple-system,BlinkMacSystemFont,"Segoe UI",Arial,sans-serif}
header{position:fixed;z-index:1100;top:14px;right:16px;padding:0;display:flex;align-items:center;justify-content:flex-end;gap:12px;pointer-events:none}header .brand{display:none}header .live-pill{pointer-events:auto;box-shadow:var(--shadow)}
.brand{display:flex;align-items:center;gap:12px}.logo{width:46px;height:46px;border-radius:15px;background:linear-gradient(145deg,#5d94f3,#3267d6);display:grid;place-items:center;color:white;font-size:24px;box-shadow:0 8px 18px #3978e833}
h1{font-size:25px;margin:0;letter-spacing:-.7px}.subtitle{color:var(--muted);font-size:13px;margin-top:4px}
.live-pill{background:#e8f8ef;color:#16834b;padding:9px 13px;border-radius:30px;font-size:12px;font-weight:700;display:flex;align-items:center;gap:8px}.dot{width:7px;height:7px;background:#20b56a;border-radius:50%}
 .nav-brand{display:flex;align-items:center;gap:11px;padding:8px 8px 16px;margin-bottom:5px;border-bottom:1px solid #e8edf4;color:#17243a}.nav-brand-icon{width:39px;height:39px;display:grid;place-items:center;border-radius:12px;background:#eaf1ff;font-size:21px}.nav-brand strong{display:block;font-size:16px;letter-spacing:-.3px}.nav-brand small{display:block;margin-top:3px;color:#718096;font-size:10px}.nav-instagram{display:flex;align-items:center;gap:9px;margin-top:auto;padding:12px 10px;border-top:1px solid #e8edf4;color:#b04483!important;text-decoration:none;font-size:12px;font-weight:750}.instagram-glyph{width:25px;height:25px;display:block;flex:none}.nav-instagram{color:#c13584!important}body.map-search-active #menuToggle{display:none!important}nav{position:fixed;z-index:1200;left:16px;top:62px;bottom:16px;width:280px;transition:transform .22s ease;display:flex;flex-direction:column;gap:7px;padding:16px;background:rgba(255,255,255,.91);border:1px solid #fff;border-radius:0;box-shadow:var(--shadow);backdrop-filter:blur(18px);overflow:auto}
nav button,nav a,.primary,.secondary,.icon-button{border:0;border-radius:12px;padding:11px 15px;font-weight:650;font-size:13px;cursor:pointer;white-space:nowrap;text-decoration:none;display:inline-block}
nav button,nav a{background:transparent;color:#66758d;text-align:left;width:100%;padding:13px 14px}nav button.active{background:var(--blue-soft);color:var(--blue);box-shadow:inset 3px 0 var(--blue)}
body.menu-closed nav{transform:translateX(calc(-100% - 28px));pointer-events:none}body:not(.menu-closed) nav{transform:translateX(0);pointer-events:auto}body.menu-closed section:not(#mapa).active{margin-left:0;padding-left:30px}#menuToggle{position:fixed;z-index:1600;left:12px;top:12px;border:0;border-radius:11px;background:#fff;color:#263957;width:44px;height:44px;padding:0;font-size:21px;box-shadow:var(--shadow);cursor:pointer}#myLocation{position:fixed;z-index:1600;right:12px;left:auto;top:auto;bottom:112px;transform:none;display:grid;place-items:center;border:1px solid #fff;border-radius:12px;background:#1765d1;color:#fff;padding:0;box-shadow:0 4px 15px #123b7466;width:44px;height:44px;font-size:0;font-weight:800;cursor:pointer}#myLocation .loc-icon{display:grid;place-items:center;background:#fff;color:#1765d1;width:29px;height:29px;border-radius:9px;font-size:21px}#myLocation:disabled{opacity:.75;cursor:wait}#myLocation:active{transform:scale(.96)}#mapZoom{position:fixed;z-index:1600;right:12px;left:auto;top:auto;bottom:12px;display:flex;flex-direction:column;overflow:hidden;border-radius:11px;background:#fff;box-shadow:var(--shadow);border:1px solid #e4eaf2}#mapZoom button{width:44px;height:42px;border:0;background:#fff;color:#263957;font-size:25px;font-weight:600;line-height:1;cursor:pointer}#mapZoom button+button{border-top:1px solid #e7edf5}#mapZoom button:active{background:#edf3ff}#locationStatus{position:fixed;z-index:1400;right:12px;left:auto;top:auto;bottom:62px;transform:none;background:#fff;padding:8px 10px;border:1px solid #dbe5f2;border-radius:11px;box-shadow:0 5px 22px #17345b25;font-size:12px;font-weight:600;display:block;max-width:230px;color:#29415f;pointer-events:none}#locationStatus:empty{display:none}body.map-controls-hidden #myLocation,body.map-controls-hidden #mapZoom,body.map-controls-hidden #locationStatus{display:none!important}main{padding:0;margin:0}
section{display:none}section.active{display:block}#mapa.active{display:block;position:fixed;inset:0;z-index:1}#mapVehicleSearchPanel{position:fixed;z-index:3000;top:22px;left:50%;transform:translateX(-50%);width:min(490px,calc(100vw - 210px));padding:8px;background:rgba(255,255,255,.97);border:1px solid #e3eaf4;border-radius:15px;box-shadow:0 8px 28px rgba(24,45,78,.2);backdrop-filter:blur(16px)}.map-search-input-wrap{display:flex;align-items:center;gap:9px;padding:0 10px;color:#52709a}.map-search-input-wrap>span{font-size:22px;line-height:1}.map-search-input-wrap input{flex:1;min-width:0;width:100%;border:0!important;outline:0!important;box-shadow:none!important;background:transparent;padding:10px 0;font-size:14px}.map-search-input-wrap button{border:0;background:#edf2f8;color:#52647e;border-radius:8px;width:29px;height:29px;font-size:20px;cursor:pointer;flex:none}#mapVehicleSearchResults{border-top:1px solid #e8edf4}#mapVehicleSearchResults button{cursor:pointer;border-radius:8px}#mapVehicleSearchResults button:hover{background:#edf4ff!important}#mapa .section-head{display:none}#mapa .map-layout{position:absolute;inset:0}#mapa .map-layout>.surface{position:absolute;inset:0;padding:0;border:0;border-radius:0;background:transparent;box-shadow:none}#mapa .map-side{position:absolute;z-index:600;right:16px;top:76px;width:230px;display:flex;flex-direction:column;gap:10px}#mapa .map-side .surface{background:rgba(255,255,255,.9);backdrop-filter:blur(14px);padding:13px;border-radius:16px}section:not(#mapa).active{position:relative;margin-left:312px;padding:88px 30px 30px}
.section-head{display:flex;justify-content:space-between;align-items:end;gap:12px;flex-wrap:wrap;margin:8px 0 16px}
h2{font-size:21px;letter-spacing:-.4px;margin:0 0 5px}.hint{font-size:13px;color:var(--muted)}
.surface{background:var(--surface);border:1px solid #fff;border-radius:20px;box-shadow:var(--shadow);padding:17px;backdrop-filter:blur(12px)}
.map-layout{display:block}
#map{height:100dvh;min-height:100dvh;width:100%;border-radius:0;z-index:1}
.map-side{display:flex;flex-direction:column;gap:12px}.stat{padding:15px;border:1px solid var(--line);border-radius:15px;background:#fff}.stat strong{display:block;font-size:25px;margin-top:6px}.stat span{font-size:12px;color:var(--muted)}
.primary{background:var(--blue);color:#fff}.secondary{background:var(--blue-soft);color:var(--blue)}.icon-button{background:var(--blue-soft);color:var(--blue);font-size:19px;padding:7px 12px}
input[type=text],input:not([type]),select{width:100%;border:1px solid var(--line);border-radius:12px;padding:12px 13px;background:#fff;color:var(--ink);outline:none;font-size:14px}
input:focus{border-color:#8bb1fa;box-shadow:0 0 0 3px #3978e81a}
.toolbar{display:flex;gap:9px;align-items:center;flex-wrap:wrap;margin-bottom:13px}.toolbar input{max-width:330px}
.table-wrap{overflow:auto;border:1px solid var(--line);border-radius:14px;background:#fff}
table{width:100%;border-collapse:collapse;min-width:560px;text-align:left;font-size:13px}
th{background:#f7f9fc;color:#738198;font-size:11px;text-transform:uppercase;letter-spacing:.5px;padding:13px 14px}
td{padding:13px 14px;border-top:1px solid #edf1f6}tbody tr:hover{background:#fafcff}
.tag{display:inline-flex;padding:5px 9px;background:#edf3ff;color:#326bd2;border-radius:20px;font-weight:700;font-size:12px}
.empty{padding:28px;text-align:center;color:var(--muted);font-size:13px}
.vehicle-label{background:#fff;color:#1d3151;border:1px solid #dce7f8;border-radius:9px;padding:5px 8px;font-weight:700;box-shadow:0 4px 12px #23395b20}
.vehicle-marker{background:transparent!important;border:0!important;width:auto!important;height:auto!important}.vehicle-dot{width:10px;height:10px;border-radius:50%;border:2px solid #fff;box-shadow:0 1px 5px #17243a88}.vehicle-dot-line{display:grid;place-items:center;box-sizing:border-box;color:#fff;border:2px solid #fff;border-radius:50%;font-weight:900;line-height:1;text-align:center;text-shadow:0 1px 2px #0008;box-shadow:0 1px 5px #17243a99;white-space:nowrap;}.vehicle-chip{transition:background .15s ease,border-color .15s ease}/* Zakładki karty pojazdu pozostają widoczne także przy podświetleniu pojazdu na mapie. */.stop-icon{width:17px;height:17px;border-radius:50%;font-size:0;border:2px solid #fff;background:#1765a8;box-shadow:0 1px 5px #142b4570}.stop-marker{background:transparent!important;border:0!important}.vehicle-marker:before,.vehicle-marker:after{display:none!important}.vehicle-chip{display:inline-flex;align-items:center;gap:7px;min-height:34px;padding:4px 11px!important;border:2px solid #eafff0!important;border-radius:22px!important;background:#079b3a!important;color:#f5fff7!important;box-shadow:0 2px 7px #071b1280,0 0 0 1px #087c32!important;font-size:15px!important;line-height:1!important;font-weight:850!important;letter-spacing:-.25px;white-space:nowrap}.vehicle-chip-arrow{width:18px;height:18px;flex:none;display:block}.vehicle-chip-vehicle{width:23px;height:23px;flex:none;display:block}.vehicle-chip-text{display:block}.stop-marker{stroke:#fff;stroke-width:2;fill:#64748b;fill-opacity:.95}.stop-icon{display:block;width:10px;height:10px;border-radius:50%;background:#1765a8;border:2px solid #fff;box-shadow:0 1px 4px #142b4560;font-size:0}.leaflet-tooltip.stop-label{background:#fff;border:1px solid #b9cce0;border-radius:6px;color:#203b5c;padding:3px 6px;font-size:10px;font-weight:700;box-shadow:0 2px 6px #142b4525}.leaflet-tooltip.stop-label:before{display:none}.stop-popup{min-width:220px;font:13px/1.45 Inter,Arial,sans-serif}.stop-line-buttons{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:8px;margin:12px 0}.stop-line-button{display:flex;flex-direction:column;align-items:center;justify-content:center;gap:4px;min-height:58px;padding:9px 5px;border:1px solid var(--line);border-radius:11px;background:var(--surface);color:var(--ink);font:inherit;cursor:pointer}.stop-line-button b{font-size:16px;color:var(--blue)}.stop-line-button small,.stop-line-title small{font-size:10px;color:var(--muted)}.stop-line-button:active{background:var(--blue-soft)}.stop-schedule-back{border:0;background:var(--blue-soft);color:var(--blue);padding:8px 11px;border-radius:9px;font-weight:750;margin:4px 0 12px;cursor:pointer}.stop-line-title{display:flex;flex-direction:column;gap:3px;padding-bottom:10px;margin-bottom:4px;border-bottom:1px solid var(--line)}.stop-line-title b{font-size:17px}.stop-action{display:block;width:100%;margin-top:9px;padding:10px 12px;border:0;border-radius:9px;background:#1765d1;color:#fff;font-weight:800;font-size:13px;cursor:pointer}.departures-card{max-width:850px}.stop-search-results{display:grid;gap:7px;margin-top:12px}.stop-search-results button{padding:10px 12px;text-align:left;border:1px solid #e0e8f3;background:#fff;border-radius:10px;color:#243c5c;cursor:pointer}.departures-list{margin-top:12px}.departure-row{display:flex;justify-content:space-between;gap:12px;padding:6px 0;border-bottom:1px solid #edf1f6}.departure-fleet{display:inline-block;margin-left:7px;padding:2px 6px;border:0;border-radius:0;background:#eaf1ff;color:#245db3;font:inherit;font-size:10px;font-weight:800;white-space:nowrap;cursor:pointer}.departure-fleet:hover{background:#d9e8ff}.vehicle-popup{min-width:190px;font:13px/1.5 Inter,Arial,sans-serif;color:#17243a}.vehicle-popup hr{border:0;border-top:1px solid #e6ebf2;margin:7px 0}.course-stops{max-height:220px;overflow-y:auto;overscroll-behavior:contain;padding:3px 5px 3px 0;margin-top:7px}.course-stop{display:flex;align-items:flex-start;gap:8px;padding:7px 2px;border-bottom:1px solid #edf1f6}.course-stop-index{display:grid;place-items:center;flex:none;width:21px;height:21px;border-radius:50%;background:#eaf1ff;color:#245db3;font-size:10px;font-weight:800}.course-stop small{display:block;color:#718096;margin-top:2px;font-size:10px}
.leaflet-tooltip.vehicle-label:before{display:none}
.vehicle-detail-overlay{position:fixed;inset:0;z-index:5000;display:none;align-items:flex-end;justify-content:center;padding:18px;pointer-events:none}.vehicle-detail-overlay.open{display:flex;pointer-events:auto}.vehicle-detail-backdrop{position:absolute;inset:0;background:rgba(12,24,42,.35);backdrop-filter:blur(2px)}.vehicle-detail-card{position:relative;width:min(620px,100%);max-height:min(82vh,850px);overflow:auto;background:#fff;border:1px solid rgba(255,255,255,.9);border-radius:24px;box-shadow:0 24px 80px rgba(12,24,42,.28);padding:20px;color:#17243a;animation:vehicleCardIn .2s ease-out}.vehicle-detail-grabber{display:none}.vehicle-detail-close{position:absolute;right:15px;top:14px;width:36px;height:36px;border:0;border-radius:50%;background:#f0f3f8;color:#34445d;font-size:25px;line-height:1;cursor:pointer}.vehicle-detail-head{display:flex;align-items:center;gap:14px;padding:5px 46px 17px 0;border-bottom:1px solid #e9eef5}.vehicle-detail-line{display:grid;place-items:center;flex:none;min-width:66px;height:66px;padding:0 8px;border-radius:18px;background:#eaf1ff;color:#1c61c7;font-size:25px;font-weight:900}.vehicle-detail-type{font-size:11px;color:#718096;font-weight:750;text-transform:uppercase;letter-spacing:.7px}.vehicle-detail-title{font-size:22px;font-weight:850;letter-spacing:-.6px;margin-top:3px}.vehicle-detail-subtitle{font-size:12px;color:#718096;margin-top:4px}.vehicle-live-status{display:inline-flex;align-items:center;gap:6px;margin-top:9px;padding:5px 9px;border-radius:20px;background:#e9f8ef;color:#16834b;font-size:11px;font-weight:800}.vehicle-live-status:before{content:"";width:6px;height:6px;border-radius:50%;background:#20b56a}.vehicle-detail-section{padding:16px 0 2px}.vehicle-detail-section h3{margin:0 0 10px;font-size:13px;color:#66758d;text-transform:uppercase;letter-spacing:.65px}.vehicle-detail-grid{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:8px}.vehicle-detail-field{min-width:0;padding:11px 12px;border:1px solid #edf1f6;border-radius:13px;background:#f9fbfe}.vehicle-detail-field span{display:block;color:#78869b;font-size:10px;font-weight:700;margin-bottom:5px}.vehicle-detail-field b{display:block;font-size:13px;overflow-wrap:anywhere}.vehicle-delay{color:#1765d1}.vehicle-detail-stops{position:relative;padding:3px 5px 3px 0;margin-top:7px;max-height:260px;overflow-y:auto;overscroll-behavior:contain;scrollbar-width:thin;scrollbar-color:#c7d5e8 transparent}.vehicle-detail-stops .course-stop{display:flex;align-items:center;gap:9px;padding:9px 3px;border-bottom:1px solid #edf1f6}.course-stop-marker{position:relative;display:flex;align-items:center;justify-content:center;align-self:stretch;flex:none;width:16px;min-height:38px;margin:0 2px}.course-stop-marker:before{content:'';position:absolute;top:-10px;bottom:-10px;left:50%;width:2px;transform:translateX(-50%);background:#a9bdd8}.course-stop-marker:after{content:'';position:relative;z-index:1;width:9px;height:9px;border:2px solid #fff;border-radius:50%;background:#2874d0;box-shadow:0 0 0 1px #2874d0}.course-stop:first-child .course-stop-marker:before{top:50%}.course-stop:last-child .course-stop-marker:before{bottom:50%}.course-stop-name{min-width:0;flex:1}.course-stop-name b{display:block;font-size:12px}.course-stop-number{display:inline-block;margin-right:5px;color:#1765d1;font-size:11px;font-weight:900}.course-stop-name small{display:block;color:#718096;margin-top:3px;font-size:10px}.course-stop{max-height:90px;overflow:hidden;transition:max-height .65s ease,opacity .65s ease,padding .65s ease,border-color .65s ease}.course-stop.passed{max-height:0!important;opacity:0;padding-top:0!important;padding-bottom:0!important;border-color:transparent!important}.course-stop-time{flex:none;display:flex;align-items:center;gap:5px;font-size:11px;font-weight:800;color:#344a68;white-space:nowrap}.course-stop-time s{color:#98a3b3;font-weight:600}.course-stop-time strong{color:#1765d1}.vehicle-detail-empty{padding:12px;border-radius:12px;background:#f7f9fc;color:#718096;font-size:12px;line-height:1.5}.vehicle-technical-list{display:grid;grid-template-columns:1fr 1fr;gap:7px}.vehicle-technical-list div{padding:8px 10px;background:#f8fafc;border-radius:9px;min-width:0}.vehicle-technical-list small{display:block;color:#7b8798;font-size:10px}.vehicle-technical-list b{display:block;margin-top:3px;font-size:11px;overflow-wrap:anywhere}@keyframes vehicleCardIn{from{transform:translateY(18px);opacity:.7}to{transform:translateY(0);opacity:1}}
@media(min-width:850px){.vehicle-detail-overlay{align-items:center;justify-content:flex-end;padding:18px 22px}.vehicle-detail-card{width:min(510px,calc(100vw - 340px));max-height:calc(100vh - 36px);border-radius:22px}}
@media(max-width:520px){.vehicle-detail-overlay{padding:0;align-items:flex-end}.vehicle-detail-backdrop{background:rgba(12,24,42,.32)}.vehicle-detail-card{width:100%;max-height:80dvh;border-radius:22px 22px 0 0;padding:12px 16px calc(20px + env(safe-area-inset-bottom));animation:vehicleCardIn .2s ease-out}.vehicle-detail-grabber{display:block;width:38px;height:4px;border-radius:8px;background:#d8dee8;margin:0 auto 12px}.vehicle-detail-close{top:12px;right:15px}.vehicle-detail-head{gap:11px;padding-top:3px}.vehicle-detail-line{min-width:58px;height:58px;border-radius:15px;font-size:22px}.vehicle-detail-title{font-size:19px}.vehicle-detail-grid{gap:7px}.vehicle-detail-field{padding:9px}.vehicle-detail-field b{font-size:12px}.vehicle-technical-list{grid-template-columns:1fr 1fr}}


.settings-grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(180px,1fr));gap:10px}
.check{display:flex;gap:9px;align-items:center;padding:12px;background:#fff;border:1px solid var(--line);border-radius:12px;font-size:13px}
.check input{accent-color:var(--blue)}
.small-note{font-size:12px;color:var(--muted);line-height:1.5;margin-top:12px}
@media(max-width:850px){
 #map{height:100dvh;min-height:100dvh}
 #mapa .map-side{width:190px}
}

/* Czynaczas-inspired dark vehicle card */
.vehicle-detail-overlay{padding:0;align-items:flex-end;justify-content:center}
.vehicle-detail-backdrop{background:rgba(0,0,0,.16);backdrop-filter:none}
.vehicle-detail-card{width:100%;max-width:none;height:76dvh;max-height:94dvh;overflow-y:auto;overscroll-behavior:contain;background:#111;color:#eee;border:0;border-radius:20px 20px 0 0;padding:12px 0 calc(16px + env(safe-area-inset-bottom));box-shadow:0 -10px 35px #0007}
.vehicle-detail-grabber{display:block;width:38px;height:4px;border-radius:8px;background:#555;margin:0 auto 12px}
.vehicle-detail-close{top:10px;right:14px;background:transparent;color:#eee;font-size:28px;z-index:2}
.vehicle-detail-head{gap:12px;padding:4px 58px 12px 16px;border:0}
.vehicle-detail-line{min-width:58px;height:48px;border-radius:8px;background:#008e68;color:#fff;font-size:23px}
.vehicle-detail-type{color:#aaa;font-size:10px}
.vehicle-detail-title{color:#f4f4f4;font-size:19px}
.vehicle-live-status{margin-top:5px;background:#087b25;color:#dfffe5;font-size:11px}
.vehicle-detail-section h3{color:#999}
.vehicle-detail-grid{gap:7px}
.vehicle-detail-field{background:#191919;border:1px solid #303030;border-radius:9px;color:#eee}
.vehicle-detail-field span{color:#999}.vehicle-detail-field b{color:#eee}
.vehicle-detail-stops{max-height:none;overflow:visible;padding:2px 0;margin-top:4px}
.vehicle-detail-stops .course-stop{min-height:58px;gap:12px;padding:9px 0;border-bottom:1px solid #292929}
.course-stop-marker{width:22px;min-height:44px}.course-stop-marker:before{width:3px;background:#00a56a}
.course-stop-marker:after{width:13px;height:13px;background:#00a56a;box-shadow:0 0 0 2px #111,0 0 0 3px #00a56a}
.course-stop-name b{color:#e7e7e7;font-size:14px}.course-stop-name small{color:#999}
.course-stop-time{color:#ddd;font-size:13px}.course-stop-time s{color:#aaa}.course-stop-time strong{color:#00c477}
.vehicle-detail-empty{background:#1b1b1b;color:#aaa}
@media(min-width:850px){.vehicle-detail-overlay{align-items:flex-end;justify-content:center;padding:0}.vehicle-detail-card{width:min(100%,850px);height:76dvh;max-height:94dvh;border-radius:20px 20px 0 0}}
@media(max-width:520px){.vehicle-detail-overlay{padding:0}.vehicle-detail-card{width:100%;height:76dvh;max-height:94dvh;border-radius:20px 20px 0 0;padding:10px 0 calc(14px + env(safe-area-inset-bottom))}.vehicle-detail-close{top:8px;right:12px}.vehicle-detail-head{padding:2px 52px 10px 16px}}


.vehicle-detail-meta{display:flex;flex-wrap:wrap;align-items:center;gap:7px;padding:0 16px 10px;color:#bdbdbd;font-size:12px}
.vehicle-detail-meta strong{color:#eee}
.vehicle-detail-tabs{display:flex;gap:0;border-bottom:1px solid #292929;margin:0 0 8px;position:sticky;top:-12px;background:#111;z-index:3}
.vehicle-detail-tabs button{flex:1;min-width:0;padding:13px 4px 11px;border:0;border-bottom:3px solid transparent;background:transparent;color:#888;font-size:clamp(10px,2.7vw,14px);font-weight:750;white-space:nowrap;cursor:pointer}
.vehicle-detail-tabs button.active{color:#00a85a;border-bottom-color:#00a85a}
.vehicle-tab-panel{display:none;padding:0 16px 12px}
.vehicle-tab-panel.active{display:block}
.vehicle-brigade-note{padding:12px;border:1px solid #303030;border-radius:10px;background:#191919;color:#bbb;font-size:12px;line-height:1.5;margin-bottom:9px}

@media(max-width:520px){#mapVehicleSearchPanel{top:74px;left:19px;right:19px;transform:none;width:auto;padding:6px;border-radius:12px}.map-search-input-wrap input{font-size:13px}.map-search-input-wrap{gap:7px}
 #mapZoom{top:154px}#myLocation{right:12px;left:auto;top:auto;bottom:12px;width:44px;height:44px;min-width:44px;min-height:44px;padding:0;font-size:0}#myLocation .loc-icon{width:29px;height:29px;font-size:21px}#locationStatus{right:12px;left:auto;bottom:62px;max-width:calc(100vw - 30px);text-align:center}
 header{top:10px;right:8px}
 .live-pill{padding:7px 9px;font-size:10px}
 nav{position:fixed;z-index:1200;left:7px;top:64px;bottom:7px;right:auto;width:230px;height:auto;flex-direction:column;justify-content:flex-start;align-items:stretch;padding:9px 7px;gap:6px;border-radius:0;overflow-y:auto}
 nav button{width:100%;flex:none;text-align:left;padding:12px 8px;font-size:11px;white-space:normal}
 nav button.active{box-shadow:inset 3px 0 var(--blue)}
 #mapa .map-side{top:58px;right:7px;width:135px;gap:6px}
 #mapa .map-side .surface{padding:8px;border-radius:11px}
 #mapa .map-side .stat strong{font-size:17px}
 #mapa .map-side .stat span{font-size:9px}
 #mapa .map-side .surface:nth-child(3){display:none}
 section:not(#mapa).active{margin-left:230px;padding:68px 9px 20px}
 section:not(#mapa).active .section-head{display:block}
 section:not(#mapa).active .surface{padding:10px}
 section:not(#mapa).active table{font-size:11px}
}

/* Responsywne panele tabel — bez przewijania poziomego */
@media(max-width:850px){
 section:not(#mapa).active{
  margin-left:0!important;
  width:100%!important;
  max-width:100vw!important;
  min-width:0!important;
  padding:76px 12px 22px!important;
  overflow-x:hidden!important;
 }
 section:not(#mapa).active .surface{
  width:100%;max-width:100%;min-width:0;padding:12px!important;
 }
 section:not(#mapa).active .section-head{margin:0 0 12px}
 section:not(#mapa).active .toolbar{width:100%;gap:8px}
 section:not(#mapa).active .toolbar input{width:100%;max-width:none;min-width:0;flex:1 1 100%}
 section:not(#mapa).active .toolbar button{flex:1 1 auto}
 .table-wrap{width:100%;max-width:100%;overflow-x:hidden}
 .table-wrap table{width:100%;min-width:0!important;table-layout:fixed;font-size:12px}
 .table-wrap th,.table-wrap td{padding:10px 6px;overflow-wrap:anywhere;word-break:break-word}
 .table-wrap th{font-size:9px;letter-spacing:0}
}
@media(max-width:520px){
 section:not(#mapa).active{padding:72px 10px 18px!important}
 section:not(#mapa).active .surface{padding:10px!important;border-radius:14px}
 section:not(#mapa).active h2{font-size:19px}
 section:not(#mapa).active .hint{font-size:11px;line-height:1.4}
 /* Pokaż także przewoźnika; ukryj tylko kolumnę akcji, by zmieścić dane */
 #activeTable .table-wrap th:nth-child(5),#activeTable .table-wrap td:nth-child(5),
 #lineResults .table-wrap th:nth-child(5),#lineResults .table-wrap td:nth-child(5){display:none}
 #activeTable .table-wrap th:nth-child(1),#lineResults .table-wrap th:nth-child(1){width:19%}
 #activeTable .table-wrap th:nth-child(2),#lineResults .table-wrap th:nth-child(2){width:14%}
 #activeTable .table-wrap th:nth-child(3),#lineResults .table-wrap th:nth-child(3){width:19%}
 #activeTable .table-wrap th:nth-child(4),#lineResults .table-wrap th:nth-child(4){width:48%}
 #activeTable .table-wrap th,#lineResults .table-wrap th{padding:6px 3px;font-size:8px}
 #activeTable .table-wrap td,#lineResults .table-wrap td{font-size:10px;padding:6px 3px;line-height:1.2}
 #activeTable .table-wrap,#lineResults .table-wrap{border-radius:10px}
 #activeTable .tag,#lineResults .tag{padding:3px 5px;font-size:10px}
}


/* Final mobile sizing overrides */
.vehicle-detail-overlay{padding:0;align-items:flex-end;justify-content:center}
.vehicle-detail-card{width:100%;max-width:none;height:76dvh;max-height:94dvh;background:#111;color:#eee;border:0;border-radius:20px 20px 0 0;padding:10px 0 calc(14px + env(safe-area-inset-bottom))}
@media(min-width:850px){.vehicle-detail-overlay{padding:0;align-items:flex-end;justify-content:center}.vehicle-detail-card{width:min(100%,850px);height:76dvh;max-height:94dvh;border-radius:20px 20px 0 0}}
@media(max-width:520px){.vehicle-detail-card{height:76dvh;max-height:94dvh;width:100%;border-radius:20px 20px 0 0;padding:10px 0 calc(14px + env(safe-area-inset-bottom))}}


/* Prostokątna karta pojazdu */
.vehicle-detail-overlay{padding:0;align-items:flex-end;justify-content:center}
.vehicle-detail-card{width:100%;max-width:850px;height:58dvh;max-height:72dvh;min-height:360px;border-radius:0;background:#111;color:#eee;border:0;overflow-y:auto;padding:12px 0 calc(16px + env(safe-area-inset-bottom))}
.vehicle-detail-line{border-radius:3px}
.vehicle-duty-courses{display:grid;gap:12px;padding:4px 0 12px}
.vehicle-duty-course{border:1px solid #303030;background:#191919;padding:11px 12px;border-radius:3px}
.vehicle-duty-course-head{display:flex;justify-content:space-between;gap:10px;align-items:center;color:#eee;font-weight:800;font-size:13px;padding-bottom:8px;border-bottom:1px solid #303030}
.vehicle-duty-course-head small{color:#9ca3af;font-weight:600;white-space:nowrap}
.vehicle-duty-stop{display:grid;grid-template-columns:minmax(0,1fr) auto;gap:10px;padding:7px 0;border-bottom:1px solid #292929;color:#ddd;font-size:12px}
.vehicle-duty-stop:last-child{border-bottom:0}
.vehicle-duty-stop time{color:#c8f7dc;font-weight:800;font-variant-numeric:tabular-nums}
.vehicle-duty-stop small{color:#8d969f;margin-left:5px}
@media(min-width:850px){.vehicle-detail-card{height:62vh;max-height:75vh;width:min(850px,calc(100vw - 300px));border-radius:0}}
@media(max-width:520px){.vehicle-detail-card{height:58dvh;max-height:72dvh;min-height:350px;width:100%;border-radius:0;padding:10px 0 calc(14px + env(safe-area-inset-bottom))}}

/* Stabilny widok mobilny: bez poziomego przesuwania i komunikatow lokalizacji */
html,body{width:100%;max-width:100%;overflow-x:hidden;overscroll-behavior-x:none}
#myLocation{width:52px;height:52px;min-width:52px;min-height:52px;border:0;border-radius:50%;background:#fff;color:#1677e8;box-shadow:0 4px 16px rgba(20,50,90,.22);display:grid;place-items:center;padding:0}
#myLocation .loc-icon{width:32px;height:32px;border-radius:0;background:transparent;color:#1677e8;display:grid;place-items:center}
#myLocation .loc-icon svg{display:block;width:30px;height:30px}
#myLocation:disabled{opacity:.7}
#locationStatus{display:none!important}
.vehicle-detail-overlay{width:100%;max-width:100vw;overflow-x:hidden}
.vehicle-detail-card{width:100%;max-width:100vw;overflow-x:hidden;overscroll-behavior-x:none;touch-action:pan-y}
@media(max-width:520px){.vehicle-detail-card{width:100vw;max-width:100vw;min-width:0;overflow-x:hidden;touch-action:pan-y}}


/* Motyw jasny/ciemny Transportie */
:root{color-scheme:light}
:root[data-theme="dark"]{color-scheme:dark;--bg:#0c0d0f;--surface:rgba(25,26,29,.96);--ink:#f1f2f4;--muted:#a0a4ad;--line:#303238;--blue:#70a7ff;--blue-soft:#202d40;--shadow:0 12px 34px rgba(0,0,0,.34)}
:root[data-theme="dark"] body{background:#0c0d0f;color:var(--ink)}
:root[data-theme="dark"] .leaflet-tile{filter:none!important}
:root[data-theme="dark"] nav,:root[data-theme="dark"] .surface,:root[data-theme="dark"] .card,:root[data-theme="dark"] .settings-grid,:root[data-theme="dark"] .theme-setting{background:#191a1d!important;color:var(--ink);border-color:#303238!important}
:root[data-theme="dark"] #mapa .map-side .surface{background:rgba(25,26,29,.94)!important;color:var(--ink)}
:root[data-theme="dark"] .check{background:#222429;color:var(--ink);border-color:#383b42}
:root[data-theme="dark"] .table-wrap{background:#191a1d;border-color:#383b42}
:root[data-theme="dark"] .primary{color:#fff}
:root[data-theme="dark"] .section-head h2{color:var(--ink)}
:root[data-theme="dark"] .empty{color:#a0a4ad}
:root[data-theme="dark"] .departure-row,:root[data-theme="dark"] .course-stop{border-color:#34373e}
:root[data-theme="dark"] .departure-fleet{background:#26384f;color:#a9caff}
:root[data-theme="dark"] #menuToggle{background:#202226;color:#f1f2f4;border:1px solid #41444b}

:root[data-theme="dark"] input,:root[data-theme="dark"] select,:root[data-theme="dark"] textarea{background:#222429!important;color:#f1f2f4!important;border-color:#41444b!important}
:root[data-theme="dark"] input::placeholder,:root[data-theme="dark"] textarea::placeholder{color:#9298a3}
:root[data-theme="dark"] table,:root[data-theme="dark"] th,:root[data-theme="dark"] td{color:var(--ink);border-color:#35383f!important}
:root[data-theme="dark"] th{background:#222429!important}
:root[data-theme="dark"] .toolbar button,:root[data-theme="dark"] .secondary{background:#292c32;color:#f1f2f4;border-color:#41444b}
:root[data-theme="dark"] nav button{color:#d7d9de}
:root[data-theme="dark"] nav button.active{background:#263c32;color:#56d49a}
:root[data-theme="dark"] .vehicle-popup,:root[data-theme="dark"] .leaflet-popup-content-wrapper,:root[data-theme="dark"] .leaflet-popup-tip{background:#202226;color:#f1f2f4}
:root[data-theme="dark"] .leaflet-control-zoom a{background:#202226;color:#f1f2f4;border-color:#41444b}
:root[data-theme="dark"] .vehicle-detail-card{background:#111!important;color:#eee!important}
:root[data-theme="dark"] .vehicle-detail-card input,:root[data-theme="dark"] .vehicle-detail-card select{background:#222!important;color:#eee!important}
.theme-setting{margin:18px 0;padding:16px;border:1px solid var(--line);border-radius:14px;background:var(--surface)}
.theme-setting h3{margin:0 0 5px;font-size:16px}
.theme-options{display:flex;gap:9px;flex-wrap:wrap;margin-top:12px}
.theme-options button{border:1px solid var(--line);background:var(--bg);color:var(--ink);border-radius:11px;padding:10px 14px;font-weight:700;cursor:pointer}
.theme-options button.selected{border-color:var(--blue);background:var(--blue-soft);color:var(--blue)}
#fleetDatabaseTable{margin-top:12px}
#fleetDatabaseTable .table-wrap{overflow-x:auto}
@media(max-width:520px){.theme-options button{flex:1 1 30%;padding:10px 7px;font-size:12px}}


/* Pelny ciemny motyw — bez bialych powierzchni i komorek tabel */
:root[data-theme="dark"] body{background:#0b0c0e!important;color:#f1f2f4!important}
:root[data-theme="dark"] main,:root[data-theme="dark"] section:not(#mapa){background:#0b0c0e;color:#f1f2f4}
:root[data-theme="dark"] .surface,:root[data-theme="dark"] .card,:root[data-theme="dark"] .table-wrap,:root[data-theme="dark"] .stat,:root[data-theme="dark"] .settings-grid,:root[data-theme="dark"] .theme-setting{background:#191a1d!important;color:#f1f2f4!important;border-color:#303238!important}
:root[data-theme="dark"] table,:root[data-theme="dark"] thead,:root[data-theme="dark"] tbody,:root[data-theme="dark"] tr,:root[data-theme="dark"] td{background:#191a1d!important;color:#f1f2f4!important}
:root[data-theme="dark"] th{background:#24262b!important;color:#c4c8d0!important}
:root[data-theme="dark"] td{border-top:1px solid #35383f!important}
:root[data-theme="dark"] tbody tr:hover,:root[data-theme="dark"] tbody tr:hover td{background:#25282e!important}
:root[data-theme="dark"] .tag{background:#26384f!important;color:#a9caff!important}
:root[data-theme="dark"] .check{background:#222429!important;color:#f1f2f4!important;border-color:#383b42!important}
:root[data-theme="dark"] #mapVehicleSearchPanel{background:rgba(25,26,29,.97)!important;border-color:#383b42!important}
:root[data-theme="dark"] .map-search-input-wrap,:root[data-theme="dark"] .map-search-input-wrap input{color:#f1f2f4!important}
:root[data-theme="dark"] .map-search-input-wrap button{background:#30343b!important;color:#f1f2f4!important}
:root[data-theme="dark"] #mapBrand{background:rgba(25,26,29,.95)!important;color:#f1f2f4!important;border-color:#383b42!important}

/* Świąteczny motyw Transportie — zielona kolorystyka */
:root[data-theme="christmas"]{color-scheme:light;--bg:#dcebdd;--surface:#c8dfca;--ink:#153d29;--muted:#52735d;--line:#a9c9ad;--blue:#176b3b;--blue-soft:#b5d5ba;--shadow:0 12px 34px rgba(18,65,37,.18)}
:root[data-theme="christmas"] body{background:#dcebdd!important;color:#153d29!important}
:root[data-theme="christmas"] main,:root[data-theme="christmas"] section:not(#mapa){background:#dcebdd;color:#153d29}
:root[data-theme="christmas"] nav,:root[data-theme="christmas"] .surface,:root[data-theme="christmas"] .card,:root[data-theme="christmas"] .theme-setting,:root[data-theme="christmas"] .settings-grid{background:#c8dfca!important;color:#153d29!important;border-color:#a9c9ad!important}
:root[data-theme="christmas"] nav button{color:#204b30}
:root[data-theme="christmas"] nav button.active{background:#a9cfae!important;color:#104b2b!important;box-shadow:inset 3px 0 #176b3b}
:root[data-theme="christmas"] .primary{background:#176b3b!important;color:#fff!important}
:root[data-theme="christmas"] .secondary,:root[data-theme="christmas"] .theme-options button{background:#b5d5ba!important;color:#174b2d!important;border-color:#8fba98!important}
:root[data-theme="christmas"] .theme-options button.selected{background:#174f31!important;color:#fff!important;border-color:#174f31!important}
:root[data-theme="christmas"] .check{background:#b8d7bd!important;color:#153d29!important;border-color:#9fc4a5!important}
:root[data-theme="christmas"] input,:root[data-theme="christmas"] select,:root[data-theme="christmas"] textarea{background:#e8f3e8!important;color:#153d29!important;border-color:#9fc4a5!important}
:root[data-theme="christmas"] input::placeholder,:root[data-theme="christmas"] textarea::placeholder{color:#64816a!important}
:root[data-theme="christmas"] table,:root[data-theme="christmas"] thead,:root[data-theme="christmas"] tbody,:root[data-theme="christmas"] tr,:root[data-theme="christmas"] td{background:#174a30!important;color:#f0fff2!important;border-color:#326b48!important}
:root[data-theme="christmas"] th{background:#103b25!important;color:#e7f5e9!important}
:root[data-theme="christmas"] tbody tr:hover,:root[data-theme="christmas"] tbody tr:hover td{background:#205b3b!important}
:root[data-theme="christmas"] .tag,:root[data-theme="christmas"] .stat{background:#174a30!important;color:#effff1!important}
:root[data-theme="christmas"] .departure-row,:root[data-theme="christmas"] .course-stop{border-color:#477b55!important}
:root[data-theme="christmas"] .departure-fleet{background:#174a30!important;color:#effff1!important}
:root[data-theme="christmas"] #menuToggle,:root[data-theme="christmas"] #myLocation,:root[data-theme="christmas"] #mapZoom button{background:#c8dfca!important;color:#174a30!important;border-color:#8fba98!important}
:root[data-theme="christmas"] #mapVehicleSearchPanel{background:#c8dfca!important;border-color:#9fc4a5!important;color:#153d29!important}
:root[data-theme="christmas"] .live-pill{background:#174a30!important;color:#eaffed!important}
:root[data-theme="christmas"] .vehicle-label{background:#174a30!important;color:#effff1!important;border-color:#326b48!important}
:root[data-theme="christmas"] .vehicle-detail-card{background:#174a30!important;color:#effff1!important;border-color:#326b48!important}
:root[data-theme="christmas"] .vehicle-detail-field,:root[data-theme="christmas"] .vehicle-technical-list div{background:#205b3b!important;color:#effff1!important;border-color:#39754e!important}
:root[data-theme="christmas"] .vehicle-detail-section h3,:root[data-theme="christmas"] .vehicle-detail-subtitle,:root[data-theme="christmas"] .vehicle-detail-type{color:#c6e8cd!important}
:root[data-theme="christmas"] .vehicle-detail-close{background:#286342!important;color:#fff!important}
:root[data-theme="christmas"] #holidayDecor{display:block}
#holidayDecor{display:none;position:fixed;inset:0;z-index:1450;pointer-events:none}
#holidayDecor .holiday-lights{position:absolute;top:0;left:0;width:100%;height:40px;background:linear-gradient(#365f42,#365f42) 0 14px/100% 3px no-repeat,radial-gradient(circle,#ffe38a 0 5px,transparent 6px) 0 14px/44px 34px repeat-x,radial-gradient(circle,#f16b63 0 5px,transparent 6px) 22px 14px/44px 34px repeat-x;filter:drop-shadow(0 1px 4px #183b2a88)}
#holidayDecor .holiday-tree{position:absolute;left:10px;bottom:calc(10px + env(safe-area-inset-bottom));font-size:clamp(42px,8vw,64px);line-height:1;filter:drop-shadow(0 3px 5px #102d1b66)}

:root[data-theme="dark"] #mapZoom,:root[data-theme="dark"] #mapZoom button{background:#202226!important;color:#f1f2f4!important;border-color:#41444b!important}
:root[data-theme="dark"] #myLocation{background:#fff!important;color:#1677e8!important}
:root[data-theme="dark"] .leaflet-popup-content-wrapper,:root[data-theme="dark"] .leaflet-popup-tip{background:#202226!important;color:#f1f2f4!important}
:root[data-theme="dark"] .leaflet-control-zoom a{background:#202226!important;color:#f1f2f4!important;border-color:#41444b!important}
:root[data-theme="dark"] .nav-brand{color:#f1f2f4;border-color:#383b42}
:root[data-theme="dark"] .nav-brand small{color:#a0a4ad}
:root[data-theme="dark"] .nav-instagram{border-color:#383b42}
:root[data-theme="dark"] .live-pill{background:#173b2c;color:#7de0ae}
:root[data-theme="dark"] .vehicle-label{background:#202226;color:#f1f2f4;border-color:#41444b}
:root[data-theme="dark"] .vehicle-detail-card{background:#111!important;color:#eee!important}

/* Mobilne menu na dole ekranu */
@media(max-width:850px){
  nav{position:fixed!important;z-index:5000!important;left:0!important;right:0!important;top:auto!important;bottom:0!important;width:100%!important;height:calc(70px + env(safe-area-inset-bottom))!important;min-height:70px;max-height:90px;padding:6px 5px calc(6px + env(safe-area-inset-bottom))!important;display:flex!important;flex-direction:row!important;align-items:stretch!important;gap:3px!important;overflow-x:auto!important;overflow-y:hidden!important;border:1px solid var(--line)!important;border-bottom:0!important;border-radius:16px 16px 0 0!important;background:rgba(255,255,255,.97)!important;box-shadow:0 -7px 26px rgba(0,0,0,.12)!important;backdrop-filter:blur(18px)}
  nav .nav-brand,nav .nav-instagram{display:none!important}
  nav button,nav a{display:flex!important;flex:1 0 72px!important;min-width:72px!important;width:auto!important;height:100%!important;align-items:center!important;justify-content:center!important;flex-direction:column!important;gap:3px!important;padding:6px 4px!important;border-radius:10px!important;text-align:center!important;white-space:normal!important;line-height:1.12!important;font-size:10px!important;font-weight:700!important}
  nav button.active{box-shadow:inset 0 2px var(--blue)!important}
  body.menu-closed nav,body:not(.menu-closed) nav{transform:none!important;pointer-events:auto!important}
  #menuToggle{display:none!important}
  section:not(#mapa).active,body.menu-closed section:not(#mapa).active{margin-left:0!important;padding:78px 16px calc(100px + env(safe-area-inset-bottom))!important}
  #myLocation{bottom:calc(84px + env(safe-area-inset-bottom))!important}
  #mapa .map-side{bottom:calc(84px + env(safe-area-inset-bottom))}
}
@media(max-width:850px){
  :root[data-theme="dark"] nav{background:rgba(20,21,24,.98)!important;border-color:#303238!important;box-shadow:0 -7px 26px rgba(0,0,0,.45)!important}
  :root[data-theme="dark"] nav button{color:#c7cbd3!important;background:transparent!important}
  :root[data-theme="dark"] nav button.active{background:#202d40!important;color:#8bb9ff!important}
}


/* Stabilne kafelki OSM bez klucza API CARTO; filtr tylko dla warstwy ciemnej */
.transportie-dark-tiles{filter:invert(1) hue-rotate(180deg) brightness(.78) contrast(.88) saturate(.78)!important}
:root[data-theme="dark"] .transportie-dark-tiles{filter:invert(1) hue-rotate(180deg) brightness(.78) contrast(.88) saturate(.78)!important}
:root[data-theme="light"] .transportie-dark-tiles{filter:none!important}
.leaflet-container{background:#202426!important}
.leaflet-tile{max-width:none!important}
/* Mapa zachowuje oryginalne kafelki i kolory */
#mapa,#mapa .map-layout,#mapa .map-layout>.surface,#map{background:#e8e5dc}
.leaflet-container{background:#e8e5dc}
:root[data-theme="dark"] #mapa .map-layout>.surface{background:transparent!important}
:root[data-theme="dark"] .leaflet-tile{filter:none!important}
@media(max-width:850px){
  #mapa .map-side{top:76px;right:12px;bottom:auto;max-height:38vh;overflow:auto}
  #mapVehicleSearchPanel{top:78px;width:calc(100vw - 92px);max-width:490px}
  #mapZoom{top:145px}
  #map{height:100dvh;min-height:100dvh}
}


/* Mapa w stylu czynaczas.pl */
#mapa,#mapa .map-layout,#mapa .map-layout>.surface,#map,.leaflet-container{background:#17191a!important}
.leaflet-tile{filter:none!important}
.stop-icon{width:27px!important;height:27px!important;display:grid!important;place-items:center!important;border-radius:50%!important;background:#07996d!important;border:2px solid #d8fff0!important;color:#fff!important;box-shadow:0 2px 8px #0008!important}
.stop-icon svg{width:17px;height:17px;display:block}
.leaflet-tooltip.stop-label{background:#202426!important;color:#f1f3f4!important;border:1px solid #59615e!important;border-radius:5px!important;box-shadow:0 2px 8px #0008!important}
.vehicle-chip{border-radius:16px!important;padding:4px 8px!important;font-size:11px!important;box-shadow:0 2px 8px #0009!important}
#mapTools{position:fixed;z-index:1600;right:12px;top:50%;transform:translateY(-50%);display:flex;flex-direction:column;overflow:hidden;border-radius:9px;background:#171819;border:1px solid #3a3c3d;box-shadow:0 4px 18px #0008}
#mapTools button{width:48px;height:48px;border:0;border-bottom:1px solid #454748;background:#171819;color:#e5e7e8;font-size:23px;cursor:pointer}
#mapTools button:last-child{border-bottom:0}
#mapTools button:active,#mapTools button.tool-off{background:#303536;color:#9ba3a5}
#mapZoom{top:auto!important;bottom:calc(88px + env(safe-area-inset-bottom))!important;right:12px!important;background:#171819!important;border:1px solid #3a3c3d!important;box-shadow:0 4px 18px #0008!important}
#mapZoom button{background:#171819!important;color:#eee!important;border-color:#454748!important}
#myLocation{bottom:calc(190px + env(safe-area-inset-bottom))!important;right:12px!important}
#mapVehicleSearchPanel{background:rgba(31,33,34,.96)!important;border-color:#424647!important}
#mapVehicleSearchPanel input{color:#f1f3f4!important}
.map-search-input-wrap{color:#c5cbcd!important}
#mapVehicleSearchResults{color:#f1f3f4}
#mapVehicleSearchResults button{color:#f1f3f4!important}
.bottom-nav{display:none}
@media(max-width:850px){
 nav{display:none!important}
 body.mobile-menu-open nav{display:flex!important;position:fixed!important;z-index:5100!important;left:8px!important;right:8px!important;top:12px!important;bottom:calc(82px + env(safe-area-inset-bottom))!important;width:auto!important;height:auto!important;max-height:none!important;min-height:0!important;flex-direction:column!important;align-items:stretch!important;overflow:auto!important;padding:12px!important;border:1px solid #3b3e40!important;border-radius:14px!important;background:rgba(25,27,28,.98)!important;box-shadow:0 12px 36px #0009!important}
 body.mobile-menu-open nav .nav-brand{display:flex!important}
 body.mobile-menu-open nav .nav-instagram{display:flex!important}
 body.mobile-menu-open nav button,body.mobile-menu-open nav a{display:flex!important;flex:0 0 auto!important;min-width:0!important;width:100%!important;height:auto!important;flex-direction:row!important;justify-content:flex-start!important;padding:12px!important;font-size:13px!important;color:#e9ecec!important}
 body.mobile-menu-open nav button.active{background:#173e32!important;color:#65d8a8!important}
 body.vehicle-detail-open #bottomNav{display:none!important;visibility:hidden!important;pointer-events:none!important}
 .bottom-nav{position:fixed;z-index:5000;left:0;right:0;bottom:0;height:calc(72px + env(safe-area-inset-bottom));padding:5px 4px calc(5px + env(safe-area-inset-bottom));display:flex;align-items:stretch;justify-content:space-around;gap:2px;background:#242627;border-top:1px solid #3b3e40;box-shadow:0 -5px 22px #0005}
 .bottom-nav button{flex:1;min-width:0;display:flex;flex-direction:column;align-items:center;justify-content:center;gap:4px;border:0;border-radius:8px;background:transparent;color:#aeb3b5;font-size:22px;cursor:pointer}
 .bottom-nav button small{font-size:10px;line-height:1.1;color:inherit}
 .bottom-nav button.active{color:#16a36b}
 #mapTools{right:10px;top:46%;transform:translateY(-50%)}
 #mapTools button{width:43px;height:43px}
 #mapZoom{bottom:calc(83px + env(safe-area-inset-bottom))!important;right:10px!important}
 #mapZoom button{width:43px;height:39px}
 #myLocation{bottom:calc(176px + env(safe-area-inset-bottom))!important;right:10px!important;width:44px!important;height:44px!important;min-width:44px!important;min-height:44px!important}
 #mapVehicleSearchPanel{top:78px;width:calc(100vw - 92px);max-width:490px}
 #mapa .map-side{display:none!important}
 body.mobile-menu-open #mapTools,body.mobile-menu-open #mapZoom,body.mobile-menu-open #myLocation{pointer-events:none;opacity:.35}
}
#mapTools{display:flex!important}\n#mapTools button{border:0!important}
 .vehicle-duty-source{color:#8eaaa0;font-size:11px;font-weight:700;padding:4px 0 9px}
.vehicle-duty-jump{position:sticky;top:0;z-index:3;width:100%;margin:0 0 10px;padding:11px;border:1px solid #00a968;border-radius:8px;background:#063d28;color:#fff;font-weight:800;cursor:pointer}
.vehicle-duty-course.is-current{border-color:#00bd70!important;box-shadow:0 0 0 1px #00bd70!important}
#odjazdy .departures-card{min-height:55vh}
#odjazdy .stop-search-results button{width:100%;text-align:left;padding:11px 12px;border:0;border-bottom:1px solid var(--line);background:transparent;color:var(--ink);font-size:14px}
#odjazdy .stop-search-results button:active{background:var(--blue-soft)}


/* Czynaczas-inspired independent bottom sheets for live departures and vehicle details. */
.vehicle-detail-card{background:#111!important;color:#eee!important;border-color:#343434!important;border-radius:22px 22px 0 0!important}
.vehicle-detail-close{background:#07951d!important;color:#fff!important;width:52px!important;height:52px!important;right:10px!important;top:-52px!important;font-size:34px!important}
.vehicle-detail-favorite{position:absolute;right:78px;top:-48px;width:42px;height:42px;border:0;border-radius:50%;background:#b00050;color:#fff;font-size:26px;z-index:4}
.vehicle-detail-grabber{background:#777!important}
.vehicle-detail-field,.vehicle-detail-empty,.vehicle-technical-list div{background:#1b1b1b!important;border-color:#383838!important;color:#eee!important}
.vehicle-detail-field span,.vehicle-detail-section h3,.vehicle-detail-type,.vehicle-detail-subtitle{color:#aaa!important}
.vehicle-detail-field b,.vehicle-detail-title,.vehicle-detail-meta{color:#eee!important}
.stop-departures-overlay{position:fixed;inset:0;z-index:5100;display:none;align-items:flex-end;justify-content:center;pointer-events:none}
.stop-departures-overlay.open{display:flex;pointer-events:auto}
.stop-departures-backdrop{position:absolute;inset:0;background:#0008}
.stop-departures-card{position:relative;width:min(620px,100%);height:76dvh;max-height:94dvh;overflow:auto;background:#111;color:#eee;border:1px solid #444;border-radius:22px 22px 0 0;padding:18px 16px calc(22px + env(safe-area-inset-bottom));box-shadow:0 -12px 40px #0008}
.stop-card-heading{display:flex;align-items:center;justify-content:space-between;gap:12px;margin-bottom:10px}
.stop-card-heading small{color:#0aa12c;font-weight:800;letter-spacing:.08em}
.stop-card-heading h3{margin:3px 0 0;font-size:22px}
.stop-card-close{flex:none;width:44px;height:44px;border:0;border-radius:50%;background:#07951d;color:white;font-size:30px}
.stop-departures-card .departure-row{display:flex;align-items:center;justify-content:space-between;gap:12px;padding:15px 10px;border:1px solid #393939;border-radius:13px;margin:10px 0;background:#151515;color:#eee}
.stop-departures-card .departure-row>span:last-child{text-align:right;white-space:nowrap}
.stop-departures-card .departure-row b{font-size:17px}
.stop-departures-card .departure-row small{color:#aaa}
.stop-departures-card .departure-fleet{margin-left:8px;background:#087e55;color:white;border:0;border-radius:7px;padding:4px 7px}
#odjazdy .stop-search-results button{width:100%;text-align:left;padding:12px;border:0;border-bottom:1px solid var(--line);background:transparent;color:var(--ink)}
#odjazdy .stop-departure-card{min-height:55vh}

/* Przystanki na mapie — styl inspirowany widokiem czynaczas.pl */
.stop-marker{background:transparent!important;border:0!important;width:48px!important;height:48px!important}
.stop-icon{display:grid!important;place-items:center;width:44px!important;height:44px!important;border-radius:50%!important;background:#009b70!important;border:2px solid rgba(255,255,255,.95)!important;color:#fff!important;box-shadow:0 2px 7px rgba(0,0,0,.5)!important}
.stop-icon svg{display:block;width:25px;height:25px}
.leaflet-tooltip.stop-label{background:transparent!important;border:0!important;border-radius:0!important;color:#2876d0!important;padding:1px 3px!important;font-size:12px!important;line-height:1.15!important;font-weight:800!important;text-align:center!important;white-space:nowrap!important;text-shadow:0 1px 2px rgba(0,0,0,.9)!important;box-shadow:none!important}
.leaflet-tooltip.stop-label:before{display:none!important}
.leaflet-tooltip.stop-label .stop-platform{display:block;font-size:11px;font-weight:800;letter-spacing:.2px}

.schedule-head{display:flex;align-items:baseline;justify-content:space-between;gap:10px;margin:8px 0 14px}.schedule-head h3{margin:0}.schedule-head small{color:var(--muted)}.schedule-direction{margin:14px 0}.schedule-direction h4{margin:8px 0;color:var(--text)}.schedule-course{border-bottom:1px solid var(--border);padding:0}.schedule-course summary{display:flex;align-items:center;gap:12px;list-style:none;cursor:pointer;padding:12px 4px}.schedule-course summary::-webkit-details-marker{display:none}.schedule-course summary>b{font-size:16px;color:var(--accent);min-width:48px}.schedule-course summary span{flex:1}.schedule-course summary small{color:var(--muted)}.schedule-stop-list{padding:0 8px 10px 16px}.schedule-stop-row{display:flex;justify-content:space-between;gap:12px;padding:7px 0;border-bottom:1px solid var(--border);font-size:13px}.schedule-stop-row small{color:var(--muted)}.schedule-stop-row b{white-space:nowrap}

/* Finalne style przystanków — nie nadpisywać starszymi regułami */
.leaflet-marker-icon.stop-marker,.leaflet-div-icon.stop-marker{background:transparent!important;border:0!important;width:48px!important;height:48px!important;overflow:visible!important;padding:0!important}.leaflet-marker-icon.stop-marker .stop-icon{display:flex!important;align-items:center!important;justify-content:center!important;position:absolute!important;left:2px!important;top:2px!important;width:44px!important;height:44px!important;min-width:44px!important;min-height:44px!important;box-sizing:border-box!important;border-radius:50%!important;background:#009b70!important;border:2px solid #fff!important;color:#fff!important;box-shadow:0 2px 7px rgba(0,0,0,.55)!important;opacity:1!important;visibility:visible!important}
.leaflet-marker-icon.stop-marker .stop-icon{display:grid!important;place-items:center!important;width:44px!important;height:44px!important;box-sizing:border-box!important;border-radius:50%!important;background:#009b70!important;border:2px solid #fff!important;color:#fff!important;box-shadow:0 2px 7px rgba(0,0,0,.55)!important}
.leaflet-marker-icon.stop-marker .stop-icon svg{display:block!important;width:25px!important;height:25px!important}
.leaflet-tooltip.stop-label{background:transparent!important;border:0!important;border-radius:0!important;color:#2876d0!important;padding:1px 3px!important;font-size:12px!important;line-height:1.15!important;font-weight:800!important;text-align:center!important;white-space:nowrap!important;text-shadow:0 1px 2px rgba(0,0,0,.95)!important;box-shadow:none!important}
.leaflet-tooltip.stop-label:before{display:none!important}
.leaflet-tooltip.stop-label .stop-platform{display:block!important;font-size:11px!important;font-weight:800!important}

/* Czytelne, klikalne ikony przystanków — zielony znacznik z białym autobusem. */
.leaflet-marker-icon.stop-marker{width:48px!important;height:48px!important;background:transparent!important;border:0!important;padding:0!important;overflow:visible!important;opacity:1!important;visibility:visible!important;pointer-events:auto!important;}
.leaflet-marker-icon.stop-marker .stop-icon{display:grid!important;place-items:center!important;width:44px!important;height:44px!important;box-sizing:border-box!important;border-radius:50%!important;background:#009b70!important;border:2px solid #fff!important;color:#fff!important;box-shadow:0 2px 7px rgba(0,0,0,.55)!important;}
.leaflet-marker-icon.stop-marker .stop-icon svg{display:block!important;width:25px!important;height:25px!important;}
.leaflet-tooltip.stop-label{z-index:1000!important;white-space:nowrap!important;}
.leaflet-popup-content-wrapper,.leaflet-popup-tip{background:#171b22;color:#f5f7fa;}
.stop-popup{min-width:230px;color:#f5f7fa;}
.stop-popup .small-note{color:#b7c0cc;}
.stop-popup .departure-row{border-color:#343b46;color:#f5f7fa;}
.stop-popup .departure-row small{color:#b7c0cc;}

/* Widoczne i klikalne znaczniki przystanków — warstwa nad pojazdami. */
#map .leaflet-stop-pane{z-index:680!important;pointer-events:none!important}
#map .leaflet-div-icon.stop-marker{display:block!important;width:42px!important;height:42px!important;background:transparent!important;border:0!important;opacity:1!important;visibility:visible!important;pointer-events:auto!important;cursor:pointer!important;z-index:10000!important}
#map .leaflet-div-icon.stop-marker .stop-icon{display:grid!important;place-items:center!important;position:absolute!important;inset:2px!important;width:44px!important;height:44px!important;min-width:44px!important;min-height:44px!important;border-radius:50%!important;background:#009b70!important;border:2px solid #fff!important;color:#fff!important;box-shadow:0 2px 9px rgba(0,0,0,.65)!important;pointer-events:auto!important}
#map .leaflet-div-icon.stop-marker .stop-icon svg{display:block!important;width:25px!important;height:25px!important;pointer-events:none!important}.vehicle-detail-close{z-index:6}

/* Widoczne, klikalne ikony przystanków — nadpisanie dawnych reguł 10px. */
.leaflet-stop-pane{z-index:680!important;pointer-events:none!important}
.leaflet-stop-pane .leaflet-marker-icon.stop-marker{width:42px!important;height:42px!important;margin-left:-21px!important;margin-top:-21px!important;display:grid!important;place-items:center!important;pointer-events:auto!important;opacity:1!important}
.leaflet-stop-pane .stop-icon{display:grid!important;place-items:center!important;width:34px!important;height:34px!important;border:2px solid #fff!important;border-radius:11px!important;background:#087b55!important;color:#fff!important;box-shadow:0 2px 9px #001b1380!important;font-size:0!important}
.leaflet-stop-pane .stop-icon svg{display:block!important;width:22px!important;height:22px!important;max-width:none!important;max-height:none!important}
.leaflet-stop-pane .leaflet-tooltip.stop-label{z-index:690!important;white-space:nowrap!important;pointer-events:none!important}
/* Poprawki kart przystanków i stabilności dotyku na telefonach */
.leaflet-stop-pane .leaflet-marker-icon.stop-marker{width:36px!important;height:36px!important;margin-left:-18px!important;margin-top:-18px!important;cursor:pointer!important;pointer-events:auto!important}
.leaflet-stop-pane .stop-icon{width:30px!important;height:30px!important;min-width:30px!important;min-height:30px!important;border-radius:9px!important}
.leaflet-stop-pane .stop-icon svg{width:19px!important;height:19px!important}
.stop-departures-card{height:68dvh;min-height:34dvh;max-height:92dvh;overflow:hidden;display:flex;flex-direction:column;touch-action:pan-y}
.stop-departures-grabber{position:relative;flex:none;width:44px;height:5px;margin:0 auto 14px;border-radius:9px;background:#777;cursor:ns-resize;touch-action:none}
.stop-departures-grabber:before{content:"";position:absolute;inset:-12px -20px}
#stopDeparturesContent{flex:1;min-height:0;overflow-y:auto;overscroll-behavior:contain;scrollbar-width:thin}
.stop-departures-card .stop-card-heading{position:sticky;top:0;background:#111;z-index:2;padding:2px 0 8px}
.stop-departures-card .departure-row{align-items:center}
.stop-departures-card .departure-row>span:first-child{min-width:0;flex:1}
.stop-departures-card .departure-row>span:last-child{flex:none;min-width:82px}
@media(min-width:700px){.stop-departures-card{height:62vh;min-height:320px;max-height:88vh}}
@media(max-width:850px){input,select,textarea{font-size:16px!important}}

/* Dragowanie kart także po nagłówku, nie tylko po małym uchwycie. */
.stop-card-heading,.vehicle-detail-head,.vehicle-detail-meta{touch-action:none;cursor:ns-resize}
.stop-card-heading button,.vehicle-detail-head button{touch-action: manipulation;cursor:pointer}
/* Panele przewijane i rozsuwane jak w czynaczas — gest na uchwycie zmienia wysokość, gest w treści przewija zawartość. */
.vehicle-detail-card{height:53dvh;max-height:94dvh;min-height:38dvh;overflow:hidden;display:flex;flex-direction:column;touch-action:pan-y}
#vehicleDetailContent{flex:1 1 auto;min-height:0;overflow-y:auto;overflow-x:hidden;overscroll-behavior:contain;-webkit-overflow-scrolling:touch;touch-action:pan-y;scrollbar-width:thin}
.vehicle-detail-grabber{flex:none;touch-action:none}
.vehicle-detail-stops{max-height:none;overflow:visible}
.stop-departures-card{height:68dvh;min-height:38dvh;max-height:94dvh;overflow:hidden;display:flex;flex-direction:column;touch-action:pan-y}
#stopDeparturesContent{flex:1 1 auto;min-height:0;overflow-y:auto;overflow-x:hidden;overscroll-behavior:contain;-webkit-overflow-scrolling:touch;touch-action:pan-y}
.stop-departures-grabber{flex:none;touch-action:none}
@media(max-width:520px){.vehicle-detail-card{height:53dvh;max-height:94dvh;min-height:38dvh}.stop-departures-card{height:68dvh;max-height:94dvh;min-height:38dvh}}

/* Drobniejsze znaczniki przystanków, prostokątne kafle odjazdów i brak zoomu przy polach na telefonach. */
.leaflet-stop-pane .leaflet-marker-icon.stop-marker{width:26px!important;height:26px!important;margin-left:-13px!important;margin-top:-13px!important}
.leaflet-stop-pane .stop-icon{width:22px!important;height:22px!important;min-width:22px!important;min-height:22px!important;border-radius:6px!important}
.leaflet-stop-pane .stop-icon svg{width:14px!important;height:14px!important}
.stop-departures-card .departure-row{border-radius:5px!important}
.stop-departures-card .departure-row-clickable{cursor:pointer;transition:background .15s ease,border-color .15s ease}
.stop-departures-card .departure-row-clickable:hover,.stop-departures-card .departure-row-clickable:focus-visible{background:#202a27!important;border-color:#087e55!important;outline:2px solid #087e55;outline-offset:1px}
.stop-departures-card .departure-fleet{display:inline-block;cursor:inherit}
@media(max-width:850px){input,select,textarea,button,.map-search-input-wrap input{font-size:16px!important}input,select,textarea{touch-action:manipulation}}


/* Poprawki interfejsu: małe kropki przystanków, widoczny X karty, bez gwiazdki na mapie. */
#mapTools{display:none!important}
#map .leaflet-marker-icon.stop-marker,#map .leaflet-div-icon.stop-marker{width:14px!important;height:14px!important;margin-left:-7px!important;margin-top:-7px!important;display:grid!important;place-items:center!important;overflow:visible!important;padding:0!important}
#map .leaflet-marker-icon.stop-marker .stop-icon,#map .leaflet-div-icon.stop-marker .stop-icon{position:static!important;inset:auto!important;display:block!important;width:10px!important;height:10px!important;min-width:10px!important;min-height:10px!important;border:1px solid #fff!important;border-radius:50%!important;background:#07996d!important;box-shadow:0 1px 4px rgba(0,0,0,.65)!important;padding:0!important}
#map .leaflet-marker-icon.stop-marker .stop-icon svg,#map .leaflet-div-icon.stop-marker .stop-icon svg{display:none!important}
.vehicle-detail-close{position:absolute!important;z-index:20!important;top:10px!important;right:12px!important;width:38px!important;height:38px!important;display:grid!important;place-items:center!important;border-radius:50%!important;background:#07951d!important;color:#fff!important;font-size:29px!important;line-height:1!important;box-shadow:0 2px 8px rgba(0,0,0,.35)!important}
.vehicle-detail-head{padding-right:58px!important}

/* Uchwyt karty pojazdu: większy obszar dotykowy na telefonach. */
@media(max-width:520px){
 .vehicle-detail-grabber{height:28px!important;min-height:28px!important;width:100%!important;margin:0 auto 8px!important;position:relative!important;display:block!important;touch-action:none!important;cursor:ns-resize!important;pointer-events:auto!important;background:transparent!important}
 .vehicle-detail-grabber:after{content:"";position:absolute;left:50%;top:11px;transform:translateX(-50%);width:44px;height:4px;border-radius:8px;background:#777}
}

/* Małe, okrągłe ikony przystanków: symbol + dyskretny wskaźnik, bez etykiet na mapie */
#map .leaflet-marker-icon.stop-marker,#map .leaflet-div-icon.stop-marker{width:26px!important;height:30px!important;margin-left:-13px!important;margin-top:-15px!important;display:block!important;overflow:visible!important;background:transparent!important;border:0!important;padding:0!important}
#map .leaflet-marker-icon.stop-marker .stop-icon,#map .leaflet-div-icon.stop-marker .stop-icon{position:relative!important;inset:auto!important;display:grid!important;place-items:center!important;width:24px!important;height:24px!important;min-width:24px!important;min-height:24px!important;box-sizing:border-box!important;border:2px solid #fff!important;border-radius:50%!important;background:#009b70!important;color:#fff!important;box-shadow:0 2px 6px #0008!important;padding:0!important}
#map .leaflet-marker-icon.stop-marker .stop-icon .stop-sign,#map .leaflet-div-icon.stop-marker .stop-icon .stop-sign{display:block!important;width:13px!important;height:13px!important;max-width:none!important;max-height:none!important}
#map .leaflet-marker-icon.stop-marker .stop-icon .stop-pointer,#map .leaflet-div-icon.stop-marker .stop-icon .stop-pointer{position:absolute!important;display:block!important;right:-4px!important;bottom:-4px!important;width:9px!important;height:9px!important;max-width:none!important;max-height:none!important}
.leaflet-tooltip.stop-label{display:none!important}

/* Ukryj przyciski mapy pod otwartymi kartami pojazdu i odjazdów. */
body.vehicle-detail-open #mapZoom,
body.vehicle-detail-open #myLocation,
body.stop-departures-open #mapZoom,
body.stop-departures-open #myLocation {
  display: none !important;
  visibility: hidden !important;
  pointer-events: none !important;
}

/* Rozszerzanie kart tylko uchwytem/nagłówkiem; treść zawsze swobodnie przewijana. */
.vehicle-detail-card,.stop-departures-card{touch-action:pan-y;will-change:height;overscroll-behavior:contain}
.vehicle-detail-grabber,.stop-departures-grabber{touch-action:none!important;cursor:ns-resize}
.vehicle-detail-card.sheet-dragging,.stop-departures-card.sheet-dragging{user-select:none}
.vehicle-detail-stops,.course-stops{touch-action:pan-y!important;-webkit-overflow-scrolling:touch;overscroll-behavior:contain}
.vehicle-detail-card{border-radius:22px 22px 0 0!important}
@media(max-width:700px){
 .vehicle-detail-overlay{padding:0!important}
 .vehicle-detail-card{width:100%!important;max-height:94dvh!important;padding:18px 16px calc(22px + env(safe-area-inset-bottom))!important}
 .stop-departures-card{width:100%!important;max-height:94dvh!important;border-radius:22px 22px 0 0!important}
}

/* Kompaktowy wygląd kart w stylu czynaczas */
.vehicle-detail-card{
 width:100%;max-width:850px;height:58dvh;min-height:300px;max-height:94dvh;
 border-radius:0!important;background:#111!important;color:#eee!important;
 padding:9px 0 calc(12px + env(safe-area-inset-bottom))!important;
 overflow-x:hidden;overflow-y:auto;box-sizing:border-box;
}
.vehicle-detail-head{gap:9px;padding:3px 48px 8px 12px}
.vehicle-detail-line{min-width:48px;height:40px;padding:0 6px;font-size:18px}
.vehicle-detail-title{font-size:15px;line-height:1.2}
.vehicle-detail-type,.vehicle-detail-subtitle{font-size:9px;line-height:1.25}
.vehicle-live-status{font-size:9px;padding:3px 7px}
.vehicle-detail-meta{gap:5px;padding:0 12px 7px;font-size:10px;line-height:1.3}
.vehicle-detail-tabs{margin-bottom:5px}
.vehicle-detail-tabs button{font-size:clamp(9px,2.4vw,12px);padding:9px 2px 8px;letter-spacing:0}
.vehicle-tab-panel{padding:0 12px 9px}
.vehicle-detail-section{padding:10px 0 1px}
.vehicle-detail-section h3{font-size:10px;margin-bottom:7px}
.vehicle-detail-grid{gap:5px}
.vehicle-detail-field{padding:7px 8px;border-radius:3px}
.vehicle-detail-field span{font-size:8px;margin-bottom:3px}
.vehicle-detail-field b{font-size:10px;line-height:1.25}
.vehicle-detail-stops .course-stop{min-height:43px;gap:8px;padding:6px 0}
.course-stop-marker{width:18px;min-height:34px}
.course-stop-marker:after{width:10px;height:10px}
.course-stop-name b{font-size:11px;line-height:1.2}
.course-stop-name small{font-size:9px}
.course-stop-time{font-size:10px}
.vehicle-brigade-note{padding:8px;border-radius:3px;font-size:10px;line-height:1.35;margin-bottom:7px}
.vehicle-duty-courses{gap:7px}
.vehicle-duty-course{padding:8px;border-radius:3px}
.vehicle-duty-course-head{font-size:10px;padding-bottom:6px}
.vehicle-duty-course-head small{font-size:9px;white-space:normal}
.vehicle-duty-stop{font-size:10px;gap:6px;padding:5px 0}
.vehicle-detail-close{width:30px;height:30px;top:7px;right:9px;font-size:23px}
.vehicle-detail-grabber{width:30px;height:3px;margin-bottom:7px}
.stop-departures-card{height:58dvh;min-height:300px;max-height:94dvh;border-radius:0;padding:10px 12px calc(12px + env(safe-area-inset-bottom))}
.stop-card-heading h3{font-size:16px;line-height:1.2}
.stop-card-heading small{font-size:9px}
.stop-card-close{width:34px;height:34px;font-size:24px}
.stop-departures-card .departure-row{gap:7px;padding:9px 7px;border-radius:3px;margin:6px 0}
.stop-departures-card .departure-row b{font-size:12px}
.stop-departures-card .departure-row small{font-size:9px}
.stop-departures-card .departure-fleet{font-size:10px;padding:3px 5px}
@media(min-width:850px){
 .vehicle-detail-card{height:58vh;max-height:94vh;width:min(850px,calc(100vw - 300px))}
}
@media(max-width:520px){
 .vehicle-detail-card{height:58dvh;min-height:300px;max-height:94dvh;width:100vw;max-width:100vw;border-radius:0!important;padding:8px 0 calc(12px + env(safe-area-inset-bottom))!important}
}

/* Układ karty pojazdu wzorowany na Czynaczas — panel nad dolną nawigacją */
@media(max-width:850px){
 .vehicle-detail-overlay{
  inset:0 0 calc(72px + env(safe-area-inset-bottom)) 0!important;
  z-index:4900!important;
  padding:0!important;
  align-items:flex-end!important;
  justify-content:center!important;
  overflow:hidden!important;
 }
 .vehicle-detail-backdrop{background:rgba(0,0,0,.12)!important;backdrop-filter:none!important}
 .vehicle-detail-card{
  position:relative!important;
  display:block!important;
  width:100%!important;max-width:100%!important;min-width:0!important;
  height:58dvh;min-height:300px!important;max-height:94dvh;
  margin:0!important;padding:8px 0 14px!important;
  box-sizing:border-box!important;overflow-x:hidden!important;overflow-y:auto!important;
  border:0!important;border-top:1px solid #292d2d!important;border-radius:0!important;
  background:#101112!important;color:#f0f2f2!important;
  box-shadow:0 -12px 32px #0008!important;
  overscroll-behavior:contain!important;-webkit-overflow-scrolling:touch!important;
 }
 .vehicle-detail-grabber{
  display:block!important;width:38px!important;height:4px!important;
  margin:0 auto 14px!important;border-radius:8px!important;background:#73797a!important;
 }
 .vehicle-detail-favorite{display:none!important}
 .vehicle-detail-close{
  position:absolute!important;top:10px!important;right:14px!important;
  z-index:8!important;width:40px!important;height:40px!important;
  border:0!important;border-radius:50%!important;background:#07951d!important;
  color:#fff!important;font-size:27px!important;line-height:40px!important;
  box-shadow:0 2px 8px #0006!important;
 }
 .vehicle-detail-head{
  display:flex!important;align-items:center!important;gap:12px!important;
  min-width:0!important;padding:4px 64px 8px 16px!important;
  border:0!important;
 }
 .vehicle-detail-line{
  display:grid!important;place-items:center!important;flex:0 0 64px!important;
  min-width:64px!important;height:64px!important;padding:0 5px!important;
  border-radius:4px!important;background:#079b62!important;color:#fff!important;
  font-size:22px!important;line-height:1!important;
 }
 .vehicle-detail-head>div:last-child{min-width:0!important}
 .vehicle-detail-type{font-size:9px!important;letter-spacing:1px!important;color:#aeb5b5!important}
 .vehicle-detail-title{
  margin-top:3px!important;font-size:17px!important;line-height:1.2!important;
  font-weight:800!important;color:#f5f6f6!important;overflow-wrap:anywhere!important;
 }
 .vehicle-live-status{
  margin-top:6px!important;padding:4px 9px!important;border-radius:16px!important;
  background:#087d36!important;color:#e5ffed!important;font-size:10px!important;
 }
 .vehicle-detail-meta{
  display:flex!important;flex-wrap:nowrap!important;align-items:center!important;
  gap:6px!important;width:100%!important;box-sizing:border-box!important;
  padding:2px 16px 12px!important;font-size:10px!important;line-height:1.25!important;
  white-space:nowrap!important;overflow-x:auto!important;overflow-y:hidden!important;
  scrollbar-width:none!important;color:#d0d4d4!important;
 }
 .vehicle-detail-meta::-webkit-scrollbar{display:none!important}
 .vehicle-detail-tabs{
  display:flex!important;position:sticky!important;top:-8px!important;z-index:5!important;
  width:100%!important;gap:0!important;margin:0 0 8px!important;
  border-bottom:1px solid #343839!important;background:#101112!important;
 }
 .vehicle-detail-tabs button{
  flex:1 1 0!important;min-width:0!important;max-width:33.333%!important;
  padding:12px 2px 10px!important;border:0!important;border-bottom:3px solid transparent!important;
  background:transparent!important;color:#999!important;
  font-size:clamp(9px,2.55vw,12px)!important;line-height:1.15!important;
  font-weight:750!important;white-space:nowrap!important;letter-spacing:0!important;
 }
 .vehicle-detail-tabs button.active{color:#00b765!important;border-bottom-color:#00ad5b!important}
 .vehicle-tab-panel{padding:0 16px 12px!important}
 .vehicle-detail-section{padding:9px 0 2px!important}
 .vehicle-detail-section h3{
  margin:0 0 8px!important;color:#aeb5b5!important;
  font-size:10px!important;line-height:1.25!important;letter-spacing:1px!important;
 }
 .vehicle-detail-grid{grid-template-columns:repeat(2,minmax(0,1fr))!important;gap:6px!important}
 .vehicle-detail-field{
  min-width:0!important;padding:8px!important;border:1px solid #343839!important;
  border-radius:4px!important;background:#171a1b!important;color:#eee!important;
 }
 .vehicle-detail-field span{font-size:9px!important;margin-bottom:3px!important;color:#9da5a5!important}
 .vehicle-detail-field b{font-size:11px!important;line-height:1.25!important;overflow-wrap:anywhere!important}
 .vehicle-detail-stops{max-height:none!important;overflow:visible!important}
 .vehicle-detail-stops .course-stop{min-height:48px!important;padding:7px 0!important;gap:8px!important}
 .course-stop-name b{font-size:12px!important;line-height:1.25!important}
 .course-stop-name small,.course-stop-time{font-size:10px!important}
 .vehicle-brigade-note{
  padding:10px!important;margin-bottom:8px!important;border:1px solid #343839!important;
  border-radius:4px!important;background:#171a1b!important;font-size:11px!important;line-height:1.4!important;
 }
 .vehicle-duty-courses{gap:8px!important;padding:3px 0 12px!important}
 .vehicle-duty-course{
  padding:9px 10px!important;border:1px solid #343839!important;
  border-radius:4px!important;background:#151819!important;
 }
 .vehicle-duty-course-head{gap:8px!important;font-size:11px!important}
 .vehicle-duty-course-head small{font-size:10px!important;white-space:normal!important}
 .vehicle-duty-stop{grid-template-columns:minmax(0,1fr) auto!important;gap:7px!important;padding:7px 0!important;font-size:11px!important}
 .bottom-nav{z-index:5002!important}
 body.vehicle-detail-open #mapTools,
 body.vehicle-detail-open #mapZoom,
 body.vehicle-detail-open #myLocation{opacity:0!important;pointer-events:none!important}
 body.vehicle-detail-open .bottom-nav{display:flex!important}
}
@media(max-width:520px){
 .vehicle-detail-card{height:58dvh;min-height:300px!important;width:100vw!important}
 .vehicle-detail-head{padding-left:14px!important}
 .vehicle-detail-meta{padding-left:14px!important;padding-right:14px!important}
 .vehicle-tab-panel{padding-left:14px!important;padding-right:14px!important}
}


/* Finalny, spójny układ mobilnej karty pojazdu — Czynaczas */
@media(max-width:850px){
 .vehicle-detail-overlay{
  inset:0 0 calc(72px + env(safe-area-inset-bottom)) 0!important;
  padding:0!important;align-items:flex-end!important;justify-content:center!important;
 }
 .vehicle-detail-card{
  width:100vw!important;max-width:100vw!important;min-width:0!important;
  height:58dvh;min-height:300px!important;max-height:94dvh;
  margin:0!important;padding:0 0 calc(12px + env(safe-area-inset-bottom))!important;
  overflow-x:hidden!important;overflow-y:auto!important;
  border:0!important;border-top:2px solid #079b62!important;border-radius:0!important;
  background:#101112!important;color:#f1f3f3!important;
  box-shadow:0 -10px 30px #0009!important;
 }
 .vehicle-detail-grabber{
  width:100%!important;height:22px!important;min-height:22px!important;
  margin:0 0 4px!important;background:transparent!important;
 }
 .vehicle-detail-grabber:after{
  content:""!important;position:absolute!important;left:50%!important;top:9px!important;
  transform:translateX(-50%)!important;width:42px!important;height:3px!important;
  border-radius:4px!important;background:#626969!important;
 }
 .vehicle-detail-head{
  min-height:62px!important;gap:10px!important;
  padding:4px 58px 8px 14px!important;margin:0!important;
  border-bottom:1px solid #303536!important;
 }
 .vehicle-detail-line{
  flex:0 0 52px!important;min-width:52px!important;height:46px!important;
  border-radius:3px!important;background:#079b62!important;color:#fff!important;
  font-size:19px!important;font-weight:850!important;
 }
 .vehicle-detail-title{font-size:15px!important;line-height:1.2!important;letter-spacing:0!important}
 .vehicle-detail-type{font-size:9px!important;letter-spacing:.7px!important}
 .vehicle-detail-subtitle{font-size:9px!important}
 .vehicle-live-status{margin-top:5px!important;padding:3px 7px!important;font-size:9px!important}
 .vehicle-detail-close{
  top:8px!important;right:10px!important;width:34px!important;height:34px!important;
  border-radius:3px!important;background:#079b62!important;color:#fff!important;
  font-size:24px!important;line-height:34px!important;
 }
 .vehicle-detail-meta{
  display:flex!important;gap:7px!important;padding:7px 14px 9px!important;
  border-bottom:1px solid #303536!important;color:#c7cece!important;
  font-size:9px!important;line-height:1.3!important;
  white-space:nowrap!important;overflow-x:auto!important;scrollbar-width:none!important;
 }
 .vehicle-detail-tabs{
  position:sticky!important;top:0!important;z-index:6!important;
  display:flex!important;gap:0!important;margin:0!important;
  border-bottom:1px solid #343a3a!important;background:#101112!important;
 }
 .vehicle-detail-tabs button{
  flex:1 1 0!important;min-width:0!important;max-width:none!important;
  padding:11px 2px 9px!important;border:0!important;border-bottom:2px solid transparent!important;
  border-radius:0!important;background:transparent!important;color:#a5adad!important;
  font-size:clamp(9px,2.45vw,11px)!important;font-weight:750!important;
  letter-spacing:0!important;white-space:nowrap!important;
 }
 .vehicle-detail-tabs button.active{color:#00bd70!important;border-bottom-color:#00bd70!important}
 .vehicle-tab-panel{padding:0 14px 14px!important}
 .vehicle-detail-section{padding:10px 0 2px!important}
 .vehicle-detail-section h3{
  margin:0 0 7px!important;color:#aab2b2!important;
  font-size:10px!important;line-height:1.25!important;letter-spacing:.7px!important;
 }
 .vehicle-detail-grid{grid-template-columns:repeat(2,minmax(0,1fr))!important;gap:5px!important}
 .vehicle-detail-field{
  min-width:0!important;padding:7px 8px!important;
  border:1px solid #303737!important;border-radius:2px!important;
  background:#171b1b!important;color:#f0f2f2!important;
 }
 .vehicle-detail-field span{font-size:8px!important;color:#9ca6a6!important;margin-bottom:3px!important}
 .vehicle-detail-field b{font-size:10px!important;line-height:1.25!important}
 .vehicle-detail-stops{max-height:none!important;overflow:visible!important}
 .vehicle-detail-stops .course-stop{min-height:43px!important;padding:6px 0!important;border-bottom:1px solid #292f2f!important}
 .course-stop-marker:before{background:#53615c!important}
 .course-stop-marker:after{background:#00a968!important;box-shadow:0 0 0 1px #00a968!important}
 .course-stop-name b{font-size:11px!important;color:#f0f2f2!important}
 .course-stop-name small,.course-stop-time{font-size:9px!important;color:#aeb8b8!important}
 .course-stop-time strong{color:#00bd70!important}
 .vehicle-brigade-note,.vehicle-duty-course{
  border:1px solid #303737!important;border-radius:2px!important;
  background:#171b1b!important;color:#e9eeee!important;
 }
 .vehicle-brigade-note{font-size:10px!important;padding:8px!important}
 .vehicle-duty-course{padding:8px!important}
 .vehicle-duty-course-head,.vehicle-duty-stop{font-size:10px!important}
}
@media(max-width:520px){
 .vehicle-detail-card{width:100vw!important;height:58dvh;max-height:94dvh}
}

/* Karta pojazdu – układ inspirowany czy na czas, bez rozciągania na boki */
.vehicle-detail-card{background:#111!important;color:#e8e8e8!important;border:0!important;border-radius:0!important;box-shadow:0 -8px 30px #0008!important;overflow-y:auto!important;overflow-x:hidden!important;padding:12px 0 calc(18px + env(safe-area-inset-bottom))!important}
.vehicle-detail-head{display:flex!important;align-items:center!important;gap:12px!important;padding:4px 58px 12px 16px!important;border-bottom:1px solid #303030!important}
.vehicle-detail-line{flex:0 0 62px!important;width:62px!important;min-width:62px!important;height:58px!important;border-radius:4px!important;background:#009b68!important;color:#fff!important;font-size:25px!important;font-weight:800!important}
.vehicle-detail-type{color:#aaa!important;font-size:10px!important;letter-spacing:.08em!important}
.vehicle-detail-title{color:#eee!important;font-size:clamp(15px,4vw,20px)!important;line-height:1.2!important;font-weight:700!important;overflow-wrap:anywhere!important}
.vehicle-live-status{color:#08a34a!important;font-size:11px!important}
.vehicle-detail-meta{display:flex!important;flex-wrap:wrap!important;gap:5px 8px!important;padding:9px 16px!important;color:#aaa!important;font-size:11px!important;line-height:1.35!important}
.vehicle-detail-meta strong{color:#eee!important}
.vehicle-detail-tabs{display:grid!important;grid-template-columns:1fr 1fr 1.8fr!important;gap:0!important;border-bottom:1px solid #333!important;margin:0!important}
.vehicle-detail-tabs button{min-width:0!important;padding:13px 4px!important;background:transparent!important;color:#929292!important;border:0!important;border-bottom:3px solid transparent!important;border-radius:0!important;font-size:clamp(10px,2.7vw,13px)!important;font-weight:700!important;white-space:nowrap!important}
.vehicle-detail-tabs button.active{color:#079b43!important;border-bottom-color:#079b43!important}
.vehicle-tab-panel{padding:10px 12px 0!important}
.vehicle-detail-section{margin:0!important;padding:0!important}
.vehicle-detail-section h3{color:#079b43!important;font-size:14px!important;margin:8px 0 12px!important}
.vehicle-detail-grid{display:grid!important;grid-template-columns:repeat(2,minmax(0,1fr))!important;gap:7px!important}
.vehicle-detail-field{min-width:0!important;background:#171717!important;border:1px solid #303030!important;border-radius:3px!important;padding:8px!important}
.vehicle-detail-field span{color:#999!important;font-size:10px!important}
.vehicle-detail-field b{color:#eee!important;font-size:12px!important;overflow-wrap:anywhere!important}
.vehicle-detail-stops{border-left:4px solid #009b68!important;margin-left:24px!important;padding-left:17px!important}
.course-stop{position:relative!important;display:grid!important;grid-template-columns:minmax(0,1fr) auto!important;align-items:center!important;gap:8px!important;padding:13px 0!important;border-bottom:1px solid #303030!important;color:#ddd!important}
.course-stop-marker{position:absolute!important;left:-26px!important;width:17px!important;height:17px!important;border:4px solid #009b68!important;background:#111!important;border-radius:50%!important}
.course-stop-name{font-size:13px!important;min-width:0!important}
.course-stop-time{font-size:13px!important;color:#ddd!important;white-space:nowrap!important}
.course-stop-time strong{display:block!important;color:#079b43!important}
.vehicle-detail-close{z-index:5!important;top:10px!important;right:12px!important;width:42px!important;height:42px!important;background:#078f19!important;color:#fff!important;border-radius:50%!important;font-size:30px!important}
.vehicle-detail-favorite{z-index:5!important;top:12px!important;right:66px!important;background:#a9004b!important;color:#fff!important}
.vehicle-detail-grabber{display:block!important;width:38px!important;height:4px!important;border-radius:0!important;background:#555!important;margin:0 auto 10px!important}
.vehicle-duty-course{background:#171717!important;border:1px solid #333!important;border-radius:3px!important}
.vehicle-duty-stop{color:#ddd!important;border-color:#333!important}
.vehicle-detail-empty{color:#aaa!important}
@media(max-width:520px){.vehicle-detail-card{width:100vw!important;max-width:100vw!important;height:58dvh;max-height:94dvh!important;min-height:38dvh!important;border-radius:0!important}.vehicle-detail-head{padding-left:14px!important}.vehicle-tab-panel{padding-left:12px!important;padding-right:12px!important}}


/* Finalny układ karty pojazdu — możliwie blisko referencji Czynaczas. */
.vehicle-detail-overlay{inset:0!important;padding:0!important;align-items:flex-end!important;justify-content:center!important;z-index:5000!important}
.vehicle-detail-backdrop{background:rgba(0,0,0,.12)!important}
.vehicle-detail-card{height:74dvh;min-height:44dvh!important;max-height:94dvh!important;width:100%!important;max-width:100%!important;border-radius:0!important;background:#111!important;color:#eee!important;border:0!important;box-shadow:0 -8px 28px #0008!important;padding:9px 0 calc(16px + env(safe-area-inset-bottom))!important;overflow:hidden!important;display:flex!important;flex-direction:column!important}
#vehicleDetailContent{flex:1 1 auto!important;min-height:0!important;overflow-y:auto!important;overflow-x:hidden!important;overscroll-behavior:contain!important;-webkit-overflow-scrolling:touch!important}
.vehicle-detail-grabber{width:38px!important;height:4px!important;min-height:4px!important;margin:0 auto 10px!important;background:#666!important;flex:none!important}
.vehicle-detail-actions{position:absolute!important;z-index:12!important;left:0!important;right:0!important;bottom:74dvh!important;transform:translateY(-8px)!important;display:flex!important;align-items:center!important;justify-content:space-around!important;padding:0 7%!important;pointer-events:none!important}
.vehicle-action{pointer-events:auto!important;width:54px!important;height:54px!important;border:0!important;border-radius:50%!important;background:#a9004b!important;color:#fff!important;font-size:27px!important;font-weight:700!important;display:grid!important;place-items:center!important;box-shadow:0 3px 12px #0007!important}
.vehicle-action.close{width:72px!important;height:72px!important;background:#078f19!important;font-size:43px!important}
.vehicle-detail-close{display:grid!important;position:absolute!important;z-index:15!important;top:10px!important;right:12px!important;width:34px!important;height:34px!important;place-items:center!important;border:0!important;border-radius:3px!important;background:#079b62!important;color:#fff!important;font-size:25px!important;line-height:1!important;cursor:pointer!important;box-shadow:none!important}.vehicle-detail-favorite{display:none!important}.vehicle-detail-actions{display:none!important}
.vehicle-detail-head{display:flex!important;align-items:center!important;gap:12px!important;padding:4px 64px 10px 16px!important;border-bottom:0!important}
.vehicle-detail-line{flex:0 0 58px!important;width:58px!important;min-width:58px!important;height:50px!important;border-radius:8px!important;background:#009b68!important;color:#fff!important;font-size:24px!important}
.vehicle-detail-title{font-size:clamp(16px,4.2vw,20px)!important;line-height:1.15!important;color:#eee!important}
.vehicle-detail-type{font-size:10px!important;color:#aaa!important}
.vehicle-live-status{background:#087b25!important;color:#e3ffe9!important;font-size:11px!important}
.vehicle-detail-meta{display:flex!important;align-items:center!important;flex-wrap:wrap!important;gap:6px 9px!important;padding:0 16px 10px!important;color:#bdbdbd!important;font-size:clamp(11px,3.2vw,15px)!important;line-height:1.35!important}
.vehicle-detail-meta strong{color:#eee!important}
.vehicle-detail-tabs{position:sticky!important;top:-9px!important;z-index:5!important;background:#111!important;display:grid!important;grid-template-columns:1fr 1fr 1.8fr!important;margin:0!important;border-bottom:1px solid #333!important}
.vehicle-detail-tabs button{font-size:clamp(10px,2.7vw,15px)!important;padding:13px 3px 10px!important;color:#888!important;border-bottom:3px solid transparent!important}
.vehicle-detail-tabs button.active{color:#00a85a!important;border-bottom-color:#00a85a!important}
.vehicle-tab-panel{padding:10px 14px 14px!important}
.vehicle-detail-section h3{color:#00a85a!important;font-size:14px!important;margin:8px 0 12px!important}
.vehicle-detail-stops{border-left:4px solid #009b68!important;margin-left:24px!important;padding-left:17px!important}
.vehicle-detail-stops .course-stop{position:relative!important;display:grid!important;grid-template-columns:minmax(0,1fr) auto!important;align-items:center!important;gap:8px!important;min-height:62px!important;padding:12px 0!important;border-bottom:1px solid #303030!important;overflow:visible!important}
.course-stop-marker{position:absolute!important;left:-29px!important;width:20px!important;height:20px!important;min-height:20px!important;border:3px solid #009b68!important;border-radius:50%!important;background:#111!important}
.course-stop-marker:before{display:none!important}.course-stop-marker:after{width:7px!important;height:7px!important;background:#00a56a!important;border:0!important;box-shadow:none!important}
.course-stop-name b{font-size:clamp(12px,3.6vw,16px)!important;color:#eee!important}
.course-stop-time{font-size:clamp(12px,3.5vw,16px)!important;color:#ddd!important}
.course-stop-time strong{color:#00c477!important}
.vehicle-detail-field{background:#191919!important;border:1px solid #303030!important;border-radius:4px!important}
@media(max-width:700px){.vehicle-detail-card{height:74dvh!important;max-height:94dvh!important;width:100vw!important;border-radius:0!important}.vehicle-detail-actions{bottom:74dvh!important}.vehicle-detail-head{padding-left:14px!important}}

\n/* Przystanki na trasie: środek znacznika dokładnie na osi pionowej linii + mały busik. */\n.vehicle-detail-stops .course-stop-marker{position:absolute!important;left:-29px!important;top:50%!important;transform:translateY(-50%)!important;width:20px!important;height:20px!important;min-height:20px!important;display:grid!important;place-items:center!important;padding:0!important;border:2px solid #111!important;border-radius:50%!important;background:#009b68!important;z-index:2!important;box-shadow:0 0 0 1px #009b68!important}\n.vehicle-detail-stops .course-stop-marker:before{display:none!important}\n.vehicle-detail-stops .course-stop-marker:after{display:none!important}\n.vehicle-detail-stops .course-stop-marker svg{display:block!important;width:11px!important;height:11px!important;fill:#fff!important}\n
/* Puste znaczniki przystanków; tylko jeden busik pokazuje aktualną pozycję pojazdu. */
.vehicle-detail-stops .course-stop-marker{position:absolute!important;top:50%!important;left:-25px!important;transform:translateY(-50%)!important;width:16px!important;height:16px!important;min-width:16px!important;min-height:16px!important;box-sizing:border-box!important;border:2px solid #00c477!important;border-radius:50%!important;background:#111!important;box-shadow:0 0 0 2px #111!important;padding:0!important;z-index:3!important}
.vehicle-detail-stops .course-stop-marker:before,.vehicle-detail-stops .course-stop-marker:after{display:none!important}
.vehicle-detail-stops .course-live-bus{position:absolute!important;transform:translate(-50%,-50%)!important;width:16px!important;height:16px!important;min-width:16px!important;min-height:16px!important;box-sizing:border-box!important;display:grid!important;place-items:center!important;border:0!important;border-radius:0!important;background:transparent!important;box-shadow:none!important;padding:0!important;margin:0!important;z-index:4!important;pointer-events:none!important}
.vehicle-detail-stops .course-live-bus svg{width:13px!important;height:13px!important;fill:#fff!important;display:block!important;filter:drop-shadow(0 1px 2px #000)!important}

/* Trasa kończy się bez pustej przestrzeni; karta dopasowuje wysokość do zawartości. */
.course-route-end{margin:2px 0 0 -17px;padding:12px 0 2px 17px;border-top:1px solid #303030;color:#00c477;font-size:11px;font-weight:800;letter-spacing:.7px;text-align:left}
.vehicle-detail-card{height:74dvh;min-height:38dvh!important;max-height:94dvh!important;overflow:hidden!important;display:flex!important;flex-direction:column!important;padding-bottom:calc(6px + env(safe-area-inset-bottom))!important;touch-action:none!important}
#vehicleDetailContent{flex:1 1 auto!important;min-height:0!important;overflow-y:auto!important;overflow-x:hidden!important;overscroll-behavior:contain!important;-webkit-overflow-scrolling:touch!important}
@media(min-width:701px){.vehicle-detail-card{height:auto!important;max-height:74vh!important}}

/* Równe, symetryczne zakładki karty pojazdu. */
.vehicle-detail-tabs{display:grid!important;grid-template-columns:repeat(3,minmax(0,1fr))!important;align-items:stretch!important;width:100%!important;gap:0!important}.vehicle-detail-tabs button{min-width:0!important;width:100%!important;padding-left:2px!important;padding-right:2px!important;font-size:clamp(9px,2.5vw,13px)!important;letter-spacing:-.15px!important}
.vehicle-detail-tabs button{display:flex!important;align-items:center!important;justify-content:center!important;min-width:0!important;min-height:46px!important;height:46px!important;margin:0!important;padding:8px 4px 9px!important;text-align:center!important;white-space:normal!important;line-height:1.15!important;box-sizing:border-box!important;border-left:0!important;border-right:0!important}
.vehicle-detail-tabs button.active{border-bottom-width:3px!important}

/* Karta pojazdu: jedna kreska do rozsuwania, a cała zawartość (w tym przystanki) przewijalna. */
.vehicle-detail-card{touch-action:pan-y!important}
.vehicle-detail-grabber{display:block!important;position:relative!important;flex:0 0 4px!important;width:42px!important;height:4px!important;min-height:4px!important;margin:2px auto 10px!important;padding:0!important;border:0!important;border-radius:4px!important;background:#777!important;touch-action:none!important;cursor:ns-resize!important}
#vehicleDetailContent{touch-action:pan-y!important;overflow-y:auto!important;overscroll-behavior-y:contain!important;-webkit-overflow-scrolling:touch!important}
.vehicle-detail-stops{touch-action:pan-y!important}
.vehicle-detail-stops .course-stop{position:relative!important}
.vehicle-detail-stops .course-stop-marker{left:-27px!important;top:50%!important;transform:translateY(-50%)!important;width:16px!important;height:16px!important;min-height:16px!important;box-sizing:border-box!important;display:grid!important;place-items:center!important;border:2px solid #00c477!important;border-radius:50%!important;background:#111!important;padding:0!important}
.vehicle-detail-stops .course-stop-marker:before,.vehicle-detail-stops .course-stop-marker:after{display:none!important}

/* Finalna obsługa karty: szeroka strefa chwytu, jedna widoczna kreska, przewijanie treści. */
.vehicle-detail-card{display:flex!important;flex-direction:column!important;overflow:hidden!important;touch-action:pan-y!important}
.vehicle-detail-grabber{position:relative!important;display:block!important;flex:0 0 44px!important;width:100%!important;height:44px!important;min-height:44px!important;margin:0!important;padding:0!important;border:0!important;border-radius:0!important;background:transparent!important;touch-action:none!important;user-select:none!important;-webkit-user-select:none!important;cursor:ns-resize!important}
.vehicle-detail-grabber:before{content:""!important;position:absolute!important;left:50%!important;top:50%!important;transform:translate(-50%,-50%)!important;width:42px!important;height:4px!important;border-radius:4px!important;background:#777!important;display:block!important}
.vehicle-detail-grabber:after{display:none!important}
#vehicleDetailContent{display:block!important;flex:1 1 0%!important;height:0!important;min-height:0!important;max-height:none!important;overflow-y:auto!important;overflow-x:hidden!important;overscroll-behavior-y:contain!important;-webkit-overflow-scrolling:touch!important;touch-action:pan-y!important}
.vehicle-detail-stops{overflow:visible!important;touch-action:pan-y!important}
.vehicle-detail-stops .course-stop{position:relative!important}
.vehicle-detail-stops .course-stop-marker{position:absolute!important;left:-27px!important;top:50%!important;transform:translateY(-50%)!important;width:16px!important;height:16px!important;min-width:16px!important;min-height:16px!important;box-sizing:border-box!important;border:2px solid #00c477!important;border-radius:50%!important;background:#111!important;padding:0!important;margin:0!important;z-index:3!important}
.vehicle-detail-stops .course-stop-marker:before,.vehicle-detail-stops .course-stop-marker:after{content:none!important;display:none!important}


/* Jedna oś trasy: znaczniki przystanków centrowane dokładnie na pionowej kresce. */
.vehicle-detail-stops{position:relative!important;border-left:0!important;margin-left:24px!important;padding-left:17px!important}
.vehicle-detail-stops:before{content:""!important;position:absolute!important;left:0!important;top:8px!important;bottom:8px!important;width:4px!important;border-radius:4px!important;background:#009b68!important;pointer-events:none!important}
.vehicle-detail-stops .course-stop-marker{left:-25px!important;top:50%!important;transform:translateY(-50%)!important;width:16px!important;height:16px!important;min-width:16px!important;min-height:16px!important;box-sizing:border-box!important;border:2px solid #00c477!important;border-radius:50%!important;background:#111!important;box-shadow:none!important;z-index:3!important}
.vehicle-detail-stops .course-stop-marker:before,.vehicle-detail-stops .course-stop-marker:after{display:none!important}


/* Widok mobilny dopasowany do referencji czynaczas: pełnoekranowa mapa i dolna nawigacja. */
@media(max-width:850px){
 html,body{height:100%;min-height:100%;overflow:hidden;background:#111!important;color:#eee!important}
 body{padding:0!important}
 header{position:fixed!important;z-index:4300!important;left:0!important;right:0!important;top:0!important;height:56px!important;min-height:56px!important;padding:0 16px!important;display:flex!important;align-items:center!important;justify-content:space-between!important;background:#242627!important;border-bottom:1px solid #383a3b!important;box-shadow:none!important}
 header .brand{gap:0!important}
 header .brand .logo,header .brand h1,header .brand .subtitle,header .live-pill{display:none!important}
 header:before,header:after{display:none!important;content:none!important}
 #mapVehicleSearchPanel{top:7px!important;left:12px!important;right:12px!important;width:auto!important;max-width:none!important;padding:4px 8px!important;background:#303334!important;border:1px solid #484b4c!important;border-radius:8px!important;box-shadow:none!important;z-index:4400!important}
 .map-search-input-wrap{padding:0 6px!important;gap:8px!important;color:#d7dddd!important}
 .map-search-input-wrap input{height:34px!important;background:transparent!important;color:#f2f4f4!important;font-size:14px!important}
 .map-search-input-wrap input::placeholder{color:#aeb5b5!important}
 main{position:fixed!important;inset:56px 0 calc(70px + env(safe-area-inset-bottom)) 0!important;margin:0!important;padding:0!important;width:100%!important;height:auto!important;overflow:hidden!important}
 #mapa{position:absolute!important;inset:0!important;margin:0!important;padding:0!important;width:100%!important;height:100%!important;overflow:hidden!important;background:#111!important}
 #mapa>.section-head{display:none!important}
 #mapa .map-layout,#mapa .map-layout>.surface,#map{position:absolute!important;inset:0!important;width:100%!important;height:100%!important;min-height:0!important;margin:0!important;padding:0!important;border:0!important;border-radius:0!important;box-shadow:none!important}
 #mapa .map-layout>.surface{background:transparent!important}
 #mapVehicleSearchPanel{top:calc(env(safe-area-inset-top) + 5px)!important;left:12px!important;right:12px!important;width:auto!important;max-width:none!important;z-index:4400!important}
 #mapZoom{right:10px!important;bottom:calc(86px + env(safe-area-inset-bottom))!important}
 #myLocation{right:10px!important;bottom:calc(190px + env(safe-area-inset-bottom))!important}
 .bottom-nav{height:calc(70px + env(safe-area-inset-bottom))!important;padding:4px 3px calc(5px + env(safe-area-inset-bottom))!important;background:#242627!important;border-top:1px solid #3b3e40!important;box-shadow:none!important}
 .bottom-nav button{font-size:23px!important;gap:3px!important;border-radius:0!important}
 .bottom-nav button small{font-size:11px!important}
 body.vehicle-detail-open #bottomNav,body.stop-departures-open #bottomNav{display:none!important;visibility:hidden!important;pointer-events:none!important}
 body.vehicle-detail-open #mapZoom,body.vehicle-detail-open #myLocation,body.vehicle-detail-open #mapTools,
 body.stop-departures-open #mapZoom,body.stop-departures-open #myLocation,body.stop-departures-open #mapTools{display:none!important;visibility:hidden!important;pointer-events:none!important}
 body.vehicle-detail-open main,body.stop-departures-open main{bottom:0!important}
}
.stop-departures-card{background:#111!important;color:#eee!important;border:1px solid #393939!important;border-radius:18px 18px 0 0!important;padding:10px 16px calc(18px + env(safe-area-inset-bottom))!important}
.stop-card-heading{min-height:54px!important;align-items:center!important;margin:0 0 8px!important;padding:2px 0 9px!important;border-bottom:1px solid #292929!important}
.stop-card-heading small{font-size:11px!important;color:#079b3a!important}
.stop-card-heading h3{font-size:20px!important;font-weight:600!important;color:#eee!important}
.stop-card-close{width:44px!important;height:44px!important;background:#07951d!important;color:#fff!important;font-size:30px!important}
.stop-card-tabs{display:flex!important;position:sticky!important;top:0!important;z-index:4!important;background:#111!important;border-bottom:1px solid #292929!important;margin:0 -16px 10px!important}
.stop-card-tabs button{flex:1!important;padding:13px 8px 11px!important;border:0!important;border-bottom:3px solid transparent!important;background:transparent!important;color:#888!important;font-size:15px!important;font-weight:750!important}
.stop-card-tabs button.active{color:#079b3a!important;border-bottom-color:#079b3a!important}
.stop-card-panel{display:none!important}
.stop-card-panel.active{display:block!important}
.stop-schedule-intro{padding:16px 4px;color:#ddd}
.stop-schedule-intro p{color:#aaa;font-size:13px}
.stop-schedule-intro button{padding:10px 14px;border:1px solid #008d62;border-radius:5px;background:transparent;color:#eee;font-weight:700}
.stop-departures-card .departure-row{background:#111!important;border:1px solid #444!important;border-radius:9px!important;padding:14px 10px!important;margin:9px 0!important;color:#eee!important}
.stop-departures-card .departure-row>span:first-child{font-size:14px!important}
.stop-departures-card .departure-row>span:last-child b{font-size:21px!important;color:#ddd!important}
.stop-departures-card .departure-row>span:last-child small{font-size:13px!important;color:#aaa!important}
.stop-departures-card .departure-fleet{background:#008d62!important;color:#fff!important;border-radius:6px!important}
.vehicle-detail-card{border-radius:18px 18px 0 0!important;background:#111!important;border-color:#393939!important}
.vehicle-detail-tabs button{font-size:14px!important}
@media(max-width:520px){.stop-departures-card{height:68dvh!important;max-height:94dvh!important}.vehicle-detail-card{height:53dvh!important}}

/* Finalny układ mapy: bez górnego paska, wyszukiwarka na jego miejscu. */
header,#mapBrand{display:none!important}
#mapVehicleSearchPanel{
 position:fixed!important;z-index:3000!important;top:12px!important;
 left:50%!important;right:auto!important;transform:translateX(-50%)!important;
 width:min(490px,calc(100vw - 112px))!important;max-width:490px!important;
 padding:7px!important;border-radius:12px!important;
}
@media(max-width:850px){
 #mapVehicleSearchPanel{
  top:12px!important;left:64px!important;right:12px!important;
  transform:none!important;width:auto!important;max-width:none!important;
  padding:6px!important;border-radius:11px!important;
 }
 .map-search-input-wrap{gap:7px!important;padding:0 8px!important}
 .map-search-input-wrap input{font-size:13px!important;padding:8px 0!important}
}


/* Wymuszone usunięcie całego starego paska nagłówka nad mapą. */
body > header,
body header,
header .brand,
header .live-pill,
header .subtitle,
#mapBrand {
  display:none!important;
  visibility:hidden!important;
  opacity:0!important;
  pointer-events:none!important;
  height:0!important;
  min-height:0!important;
  max-height:0!important;
  margin:0!important;
  padding:0!important;
  border:0!important;
}
#mapVehicleSearchPanel{
  position:fixed!important;
  top:12px!important;
  left:64px!important;
  right:12px!important;
  width:auto!important;
  max-width:none!important;
  transform:none!important;
  z-index:3000!important;
}
@media(min-width:851px){
 #mapVehicleSearchPanel{left:66px!important;right:66px!important;width:auto!important;max-width:490px!important}
}

/* Ostateczny pasek mapy: ukryj nagłówek także w mobilnym układzie z wcześniejszych reguł. */
body > header,
body header,
#mapBrand{
 display:none!important;
 visibility:hidden!important;
 opacity:0!important;
 pointer-events:none!important;
 height:0!important;
 min-height:0!important;
 max-height:0!important;
 margin:0!important;
 padding:0!important;
 border:0!important;
}
#mapVehicleSearchPanel{
 position:fixed!important;
 z-index:6000!important;
 top:12px!important;
 left:50%!important;
 right:auto!important;
 transform:translateX(-50%)!important;
 width:min(490px,calc(100vw - 112px))!important;
 max-width:490px!important;
 min-height:48px!important;
 padding:7px 10px!important;
 border:1px solid #4b5553!important;
 border-radius:12px!important;
 background:rgba(25,28,29,.97)!important;
 box-shadow:0 5px 22px rgba(0,0,0,.42)!important;
}
.map-search-input-wrap{min-height:32px!important;gap:10px!important;padding:0 8px!important;color:#d9e3df!important}
.map-search-input-wrap>span{font-size:23px!important;line-height:1!important}
.map-search-input-wrap input{
 min-height:34px!important;
 padding:7px 0!important;
 color:#f4f7f5!important;
 font-size:15px!important;
 font-weight:550!important;
}
.map-search-input-wrap input::placeholder{color:#aab5b0!important;opacity:1!important}
.map-search-input-wrap button{width:30px!important;height:30px!important;flex:0 0 30px!important}
@media(max-width:850px){
 #mapVehicleSearchPanel{
  top:12px!important;left:64px!important;right:12px!important;
  transform:none!important;width:auto!important;max-width:none!important;
  min-height:48px!important;padding:7px 8px!important;
 }
 .map-search-input-wrap input{font-size:14px!important}
}
/* Busik jest jednym, okrągłym znacznikiem wyśrodkowanym na osi trasy. */
.vehicle-detail-stops .course-live-bus{
 position:absolute!important;
 display:grid!important;
 place-items:center!important;
 box-sizing:border-box!important;
 width:22px!important;height:22px!important;
 min-width:22px!important;min-height:22px!important;
 padding:0!important;margin:0!important;
 border:2px solid #111!important;
 border-radius:50%!important;
 background:#00a968!important;
 box-shadow:0 0 0 2px #00c477,0 2px 6px #0009!important;
 transform:translate(-50%,-50%)!important;
 z-index:8!important;
 pointer-events:none!important;
}
.vehicle-detail-stops .course-live-bus svg{
 display:block!important;width:12px!important;height:12px!important;
 margin:0!important;fill:#fff!important;
}


/* Wymuszone białe napisy i ikony w wyszukiwarce mapy. */
#mapVehicleSearchPanel,
#mapVehicleSearchPanel *,
#mapVehicleSearchPanel .map-search-input-wrap,
#mapVehicleSearchPanel .map-search-input-wrap>span,
#mapVehicleSearchPanel button{
 color:#fff!important;
}
#mapVehicleSearchPanel input,
#mapVehicleSearchPanel input[type="search"]{
 color:#fff!important;
 -webkit-text-fill-color:#fff!important;
 caret-color:#fff!important;
}
#mapVehicleSearchPanel input::placeholder,
#mapVehicleSearchPanel input::-webkit-input-placeholder{
 color:#fff!important;
 -webkit-text-fill-color:#fff!important;
 opacity:1!important;
}
#mapVehicleSearchPanel #clearMapVehicleSearch{
 color:#fff!important;
 background:#343a3a!important;
}


/* Usuń całkowicie ciemny pas nad wyszukiwarką — również jego tło i obszar. */
html body > header,
html body header,
html body > header::before,
html body > header::after{
 display:none!important;
 visibility:hidden!important;
 background:transparent!important;
 border:0!important;
 box-shadow:none!important;
 height:0!important;
 min-height:0!important;
 max-height:0!important;
 padding:0!important;
 margin:0!important;
}
html body #mapVehicleSearchPanel{
 top:12px!important;
}


/* FIX: po ukryciu nagłówka mapa nie może zostawiać pustego, czarnego pasa 56 px. */
@media(max-width:850px){
  html body > header{display:none!important;visibility:hidden!important;height:0!important;min-height:0!important;max-height:0!important;padding:0!important;margin:0!important;border:0!important;background:transparent!important}
  html body main{position:fixed!important;inset:0 0 calc(70px + env(safe-area-inset-bottom)) 0!important;top:0!important;height:auto!important;margin:0!important;padding:0!important}
  html body #mapa{top:0!important;inset:0!important}
  html body #mapVehicleSearchPanel{top:calc(env(safe-area-inset-top) + 8px)!important;left:64px!important;right:12px!important;width:auto!important;max-width:none!important;transform:none!important;z-index:6000!important}
}

/* Jedna wyraźniejsza gruba oś trasy: większe kropki i busik na wspólnym środku. */
.vehicle-detail-stops{
  position:relative!important;
  display:flow-root!important;
  height:max-content!important;
  min-height:0!important;
  overflow:visible!important;
  border-left:0!important;
  padding:3px 5px 3px 32px!important;
  background:none!important;
}
.vehicle-detail-stops:before{
  content:""!important;
  position:absolute!important;
  left:var(--route-axis-left, 13px)!important;
  top:var(--route-axis-top, 0px)!important;
  bottom:auto!important;
  height:var(--route-axis-height, 0px)!important;
  width:6px!important;
  transform:translateX(-50%)!important;
  border:0!important;
  border-radius:3px!important;
  background:#00c477!important;
  pointer-events:none!important;
}
.vehicle-detail-stops:after{display:none!important;content:none!important}
.vehicle-detail-stops .course-stop{
  position:relative!important;
  display:flex!important;
  align-items:center!important;
  min-height:66px!important;
  padding:20px 3px!important;
}
.vehicle-detail-stops .course-stop-marker{
  position:absolute!important;
  left:-30px!important;
  top:50%!important;
  transform:translateY(-50%)!important;
  display:grid!important;
  place-items:center!important;
  width:22px!important;
  height:22px!important;
  min-width:22px!important;
  min-height:22px!important;
  margin:0!important;
  padding:0!important;
  box-sizing:border-box!important;
  border:2px solid #00c477!important;
  border-radius:50%!important;
  background:#111!important;
  box-shadow:0 0 0 1px #111!important;
  z-index:3!important;
}
.vehicle-detail-stops .course-stop-marker:before,
.vehicle-detail-stops .course-stop-marker:after{display:none!important;content:none!important}
.vehicle-detail-stops .course-live-bus{
  position:absolute!important;
  transform:translate(-50%,-50%)!important;
  display:grid!important;
  place-items:center!important;
  width:20px!important;
  height:20px!important;
  min-width:20px!important;
  min-height:20px!important;
  margin:0!important;
  padding:0!important;
  box-sizing:border-box!important;
  border:2px solid #00c477!important;
  border-radius:50%!important;
  background:#111!important;
  box-shadow:0 0 0 1px #111!important;
  line-height:0!important;
  z-index:4!important;
  pointer-events:none!important;
}
.vehicle-detail-stops .course-live-bus svg{
  display:block!important;
  width:12px!important;
  height:12px!important;
  margin:0!important;
  fill:#fff!important;
}
.vehicle-detail-stops .course-stop-marker svg{display:none!important}
.vehicle-detail-stops .course-route-end{
  margin:2px 0 0 -25px!important;
  padding:10px 0 2px 25px!important;
  border-top:0!important;
}
\n/* Wyszukiwarka przesunięta do lewej; status połączenia z feedem GPS ZTM. */\n@media(max-width:850px){#mapVehicleSearchPanel{left:12px!important;right:12px!important;width:auto!important;max-width:none!important;transform:none!important}}\n.gps-connection-status{display:flex;align-items:center;gap:7px;margin:2px 7px 3px;padding:5px 8px;border-top:1px solid #454b4c;color:#c5cbcd;font-size:11px;font-weight:700;line-height:1.2}\n.gps-connection-status i{display:block;flex:none;width:8px;height:8px;border-radius:50%;background:#e5a323;box-shadow:0 0 0 3px #e5a32322}\n.gps-connection-status.is-connected{color:#7ee0aa}.gps-connection-status.is-connected i{background:#20c875;box-shadow:0 0 0 3px #20c87525}\n.gps-connection-status.is-disconnected{color:#ff9292}.gps-connection-status.is-disconnected i{background:#ef5350;box-shadow:0 0 0 3px #ef535025}\n
/* Osobna sekcja wyszukiwarki i skrót lupą na mapie. */
#mapa #openVehicleSearch{position:fixed;z-index:1600;top:12px;left:66px;width:44px;height:44px;display:grid;place-items:center;border:1px solid #45494a;border-radius:10px;background:#202526;color:#f2f5f4;font-size:27px;line-height:1;box-shadow:0 4px 16px #0007;cursor:pointer}
#mapa #openVehicleSearch:active{transform:scale(.96)}
#wyszukiwarka #mapVehicleSearchPanel{position:relative;inset:auto;left:auto;top:auto;transform:none;width:100%;max-width:760px;margin:0;padding:14px;background:var(--surface);border:1px solid var(--line);border-radius:14px;box-shadow:var(--shadow);backdrop-filter:none}
#wyszukiwarka .map-search-input-wrap{min-height:44px;gap:10px;padding:0 8px;color:var(--ink)}
#wyszukiwarka .map-search-input-wrap input{color:var(--ink);font-size:16px}
#wyszukiwarka #mapVehicleSearchResults{max-height:60vh!important;color:var(--ink)}
#wyszukiwarka #mapVehicleSearchResults button{color:var(--ink)!important}
#wyszukiwarka .gps-connection-status{border-top:1px solid var(--line);color:var(--muted)}
#wyszukiwarka .gps-connection-status.is-connected{color:#16834b}
#wyszukiwarka .gps-connection-status.is-disconnected{color:#c53b3b}
@media(max-width:850px){#mapa #openVehicleSearch{top:12px;left:66px}#wyszukiwarka #mapVehicleSearchPanel{max-width:none;padding:12px}}


/* Dopasowanie świątecznego menu i lupy do zielonego motywu. */
:root[data-theme="christmas"] nav,
:root[data-theme="christmas"] body.mobile-menu-open nav{background:#123d2b!important;border:1px solid #285d40!important;color:#f1fff3!important;box-shadow:0 12px 36px rgba(0,25,12,.55)!important}
:root[data-theme="christmas"] nav .nav-brand{color:#f1fff3!important;border-color:#39704e!important}
:root[data-theme="christmas"] nav .nav-brand small{color:#b4d7bd!important}
:root[data-theme="christmas"] nav button,:root[data-theme="christmas"] nav a{color:#e8f6eb!important}
:root[data-theme="christmas"] nav button.active{background:#245b3c!important;color:#fff!important;box-shadow:inset 4px 0 #f0c85c!important}
:root[data-theme="christmas"] nav .nav-instagram{border-color:#39704e!important;color:#f1c1df!important}
:root[data-theme="christmas"] #mapa #openVehicleSearch{top:auto!important;left:14px!important;right:auto!important;bottom:calc(92px + env(safe-area-inset-bottom))!important;width:48px!important;height:48px!important;border:1px solid #4d9567!important;border-radius:12px!important;background:#174f32!important;color:#ff514d!important;font-size:32px!important;font-weight:900!important;box-shadow:0 4px 18px #001b0dcc!important}
:root[data-theme="christmas"] #mapa #openVehicleSearch:active{transform:scale(.95)}
@media(min-width:851px){:root[data-theme="christmas"] #mapa #openVehicleSearch{bottom:18px!important}}


/* Górny pasek mapy w stylu aplikacji transportowej. */
@media(max-width:850px){
 #mapTopBar{position:fixed!important;z-index:4305!important;top:env(safe-area-inset-top,0px)!important;left:0!important;right:0!important;height:56px!important;display:flex!important;align-items:center!important;justify-content:space-between!important;padding:0 18px 0 20px!important;background:#242627!important;border-bottom:1px solid #383a3b!important;box-shadow:0 2px 8px #0003!important}
 #mapTopBar strong{font-size:20px!important;line-height:1!important;font-weight:750!important;letter-spacing:.1px!important;color:#f4f6f5!important}
 #mapTopBar #openVehicleSearch{position:static!important;inset:auto!important;transform:none!important;width:44px!important;height:44px!important;display:grid!important;place-items:center!important;border:0!important;border-radius:50%!important;background:transparent!important;color:#f4f6f5!important;font-size:34px!important;font-weight:500!important;box-shadow:none!important;padding:0!important}
 #mapTopBar #openVehicleSearch:active{background:#ffffff18!important}
 main{top:calc(env(safe-area-inset-top,0px) + 56px)!important}
 #mapa{top:0!important}
}
:root[data-theme="light"] #mapTopBar{background:#f7f8f7!important;border-bottom-color:#dfe4e0!important}
:root[data-theme="light"] #mapTopBar strong,:root[data-theme="light"] #mapTopBar #openVehicleSearch{color:#202722!important}
:root[data-theme="christmas"] #mapTopBar{background:#123d2b!important;border-bottom-color:#285d40!important}
:root[data-theme="christmas"] #mapTopBar strong,:root[data-theme="christmas"] #mapTopBar #openVehicleSearch{color:#effff2!important}


/* Usunięcie lampek ze świątecznego paska; pozostaje zielony pasek z napisem Transportie. */
:root[data-theme="christmas"] #mapTopBar{background-image:none!important;}
:root[data-theme="christmas"] #holidayDecor .holiday-lights{display:none!important;}

/* Świąteczny pasek: lampki są widoczne na pasku, a nazwa leży NA NICH */
:root[data-theme="christmas"] #mapTopBar{
 position:fixed!important;top:env(safe-area-inset-top,0px)!important;left:0!important;right:0!important;
 transform:none!important;width:100%!important;height:40px!important;min-height:40px!important;
 padding:0 12px!important;margin:0!important;display:flex!important;align-items:center!important;
 justify-content:center!important;gap:8px!important;
 background-color:#123d2b!important;
 background-image:
  linear-gradient(#365f42,#365f42),
  radial-gradient(circle,#ffe38a 0 5px,transparent 6px),
  radial-gradient(circle,#f16b63 0 5px,transparent 6px);
 background-repeat:no-repeat,repeat-x,repeat-x!important;
 background-position:0 10px,0 14px,22px 14px!important;
 background-size:100% 3px,44px 34px,44px 34px!important;
 border:0!important;border-bottom:1px solid #285d40!important;
 box-shadow:0 3px 12px rgba(0,20,10,.28)!important;z-index:1451!important;
 pointer-events:none!important;
}
:root[data-theme="christmas"] #mapTopBar strong{
 position:absolute!important;left:50%!important;top:50%!important;transform:translate(-50%,-50%)!important;
 white-space:nowrap!important;color:#fff3c4!important;font-size:clamp(16px,4.5vw,21px)!important;
 font-weight:900!important;letter-spacing:1.2px!important;
 padding:4px 13px!important;border-radius:8px!important;
 background:#123d2b!important;border:1px solid rgba(255,227,138,.38)!important;
 box-shadow:0 1px 7px rgba(0,0,0,.32)!important;
 text-shadow:0 0 4px #ffe38a,0 0 9px rgba(255,227,138,.75)!important;
}
:root[data-theme="christmas"] #mapTopBar #openVehicleSearch{
 position:absolute!important;right:10px!important;top:50%!important;transform:translateY(-50%)!important;
 pointer-events:auto!important;color:#fff3c4!important;background:rgba(10,48,31,.82)!important;
 border:1px solid rgba(255,227,138,.42)!important;border-radius:50%!important;
}


/* Panel administracyjny: niezależne przewijanie całej zawartości na telefonie i komputerze */
#administracja.active{height:100dvh;max-height:100dvh;overflow-y:auto;overflow-x:hidden;overscroll-behavior-y:contain;-webkit-overflow-scrolling:touch;padding-bottom:calc(32px + env(safe-area-inset-bottom))}
#administracja .surface{min-height:0}
#adminUsers{min-height:0}
.admin-user-row{display:flex;align-items:center;justify-content:space-between;gap:12px;flex-wrap:wrap;padding:12px 0;border-bottom:1px solid #edf1f6}
.admin-user-actions{display:flex;gap:7px;align-items:center;flex-wrap:wrap}
.admin-delete-button{background:#fff0f0!important;color:#b42318!important;border:1px solid #f3c5c2!important}
.admin-delete-button:disabled{opacity:.55;cursor:wait}
@media(max-width:850px){#administracja.active{padding-top:76px!important;padding-bottom:calc(90px + env(safe-area-inset-bottom))!important}}

/* Świąteczny dolny pasek nawigacji — bez zmian w mapie i markerach przystanków */
:root[data-theme="christmas"] #bottomNav{
  height:calc(92px + env(safe-area-inset-bottom))!important;
  padding:13px 5px calc(9px + env(safe-area-inset-bottom))!important;
  background-color:#103b27!important;
  background-image:
    radial-gradient(circle at 12px 20px,rgba(255,255,255,.92) 0 1.5px,transparent 2px),
    radial-gradient(circle at 34px 42px,rgba(255,255,255,.72) 0 1.4px,transparent 2px),
    radial-gradient(circle at 58px 15px,rgba(255,255,255,.78) 0 1.2px,transparent 2px),
    linear-gradient(180deg,#174b30 0%,#0d3423 100%)!important;
  background-size:76px 58px,83px 62px,91px 64px,100% 100%!important;
  border-top:5px solid #f4f7ed!important;
  box-shadow:0 -5px 22px rgba(0,20,10,.4)!important;
}
:root[data-theme="christmas"] #bottomNav button{
  position:relative!important;gap:5px!important;border-radius:0!important;
  color:#e7f2e9!important;font-size:25px!important;font-weight:700!important;
}
:root[data-theme="christmas"] #bottomNav button small{
  color:#eaf5ec!important;font-size:10px!important;font-weight:800!important;
  text-transform:uppercase;letter-spacing:.25px;
}
:root[data-theme="christmas"] #bottomNav button.active{color:#ffe28a!important}
:root[data-theme="christmas"] #bottomNav button.active small{color:#ffe8a6!important}
:root[data-theme="christmas"] #bottomNav button:nth-child(2) span,
:root[data-theme="christmas"] #bottomNav button:nth-child(4) span,
:root[data-theme="christmas"] #bottomNav button:nth-child(5) span{filter:drop-shadow(0 1px 2px #0008)}
:root[data-theme="christmas"] #holidayDecor .holiday-tree{
  bottom:calc(94px + env(safe-area-inset-bottom))!important;
  filter:drop-shadow(0 3px 6px #071d12)!important;
}
@media(max-width:520px){
  :root[data-theme="christmas"] #bottomNav{height:calc(88px + env(safe-area-inset-bottom))!important}
  :root[data-theme="christmas"] #bottomNav button{font-size:25px!important}
  :root[data-theme="christmas"] #bottomNav button small{font-size:9px!important}
}


/* Dopieszczony świąteczny motyw mobilny — wyłącznie warstwa wizualna */
@media(max-width:850px){
 :root[data-theme="christmas"] main{
   top:calc(env(safe-area-inset-top,0px) + 64px)!important;
 }
 :root[data-theme="christmas"] #mapTopBar{
   top:env(safe-area-inset-top,0px)!important;
   height:64px!important;min-height:64px!important;
   padding:0 12px!important;
   background-color:#103b29!important;
   background-image:
    url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' width='84' height='64' viewBox='0 0 84 64'%3E%3Cpath d='M0 3 Q21 25 42 3 T84 3' fill='none' stroke='%23091f16' stroke-width='2'/%3E%3Cellipse cx='10' cy='30' rx='5' ry='9' fill='%23d94b43' stroke='%23f8e5bb' stroke-width='1.5'/%3E%3Cellipse cx='31' cy='39' rx='5' ry='9' fill='%23f0b84c' stroke='%23fff0c8' stroke-width='1.5'/%3E%3Cellipse cx='53' cy='31' rx='5' ry='9' fill='%234da875' stroke='%23d8f1dc' stroke-width='1.5'/%3E%3Cellipse cx='75' cy='40' rx='5' ry='9' fill='%23d94b43' stroke='%23f8e5bb' stroke-width='1.5'/%3E%3C/svg%3E"),
    linear-gradient(180deg,#164a33 0%,#0d3424 100%)!important;
   background-repeat:repeat-x,no-repeat!important;
   background-size:84px 64px,100% 100%!important;
   background-position:center top,center!important;
   border-bottom:2px solid #3c7651!important;
   box-shadow:0 3px 12px rgba(0,20,10,.35)!important;
   z-index:1451!important;
 }
 :root[data-theme="christmas"] #mapTopBar strong{
   top:50%!important;left:50%!important;transform:translate(-50%,-50%)!important;
   padding:5px 18px!important;border-radius:13px!important;
   background:rgba(13,54,35,.96)!important;
   border:1px solid rgba(255,226,145,.65)!important;
   color:#fff1bd!important;font-size:clamp(17px,4.7vw,22px)!important;
   letter-spacing:1.2px!important;
   box-shadow:0 0 8px rgba(255,220,130,.32),inset 0 0 8px rgba(255,255,255,.07)!important;
   text-shadow:0 0 5px #ffe9a7,0 0 11px rgba(255,219,120,.8)!important;
 }
 :root[data-theme="christmas"] #mapTopBar #openVehicleSearch{
   right:8px!important;color:#fff0bd!important;
 }
 :root[data-theme="christmas"] #bottomNav{
   height:calc(106px + env(safe-area-inset-bottom))!important;
   padding:9px 5px calc(7px + env(safe-area-inset-bottom))!important;
   display:flex!important;align-items:stretch!important;gap:2px!important;
   background-color:#dce8fa!important;
   background-image:url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' width='94' height='66' viewBox='0 0 94 66'%3E%3Cg fill='%23ffffff' opacity='.88' font-family='Arial,sans-serif' font-size='22'%3E%3Ctext x='5' y='23'%3E%E2%9D%84%3C/text%3E%3Ctext x='48' y='56' font-size='17'%3E%E2%9D%84%3C/text%3E%3Ctext x='76' y='18' font-size='13'%3E%E2%9D%84%3C/text%3E%3C/g%3E%3C/svg%3E"),
    linear-gradient(180deg,#e3edfc 0%,#cfdef4 100%)!important;
   background-repeat:repeat, no-repeat!important;
   background-size:94px 66px,100% 100%!important;
   border-top:3px solid #f7fbff!important;
   box-shadow:0 -4px 18px rgba(18,45,75,.18)!important;
 }
 :root[data-theme="christmas"] #bottomNav button{
   min-width:0!important;flex:1 1 20%!important;
   display:flex!important;flex-direction:column!important;
   justify-content:center!important;align-items:center!important;
   gap:5px!important;padding:4px 1px!important;
   color:#17452f!important;background:transparent!important;
   border:0!important;border-radius:0!important;
   font-size:initial!important;
 }
 :root[data-theme="christmas"] #bottomNav .nav-icon{
   width:36px!important;height:36px!important;display:grid!important;
   place-items:center!important;color:#17452f!important;
   filter:drop-shadow(0 1px 1px rgba(255,255,255,.8))!important;
 }
 :root[data-theme="christmas"] #bottomNav .nav-icon svg{
   display:block!important;width:100%!important;height:100%!important;
 }
 :root[data-theme="christmas"] #bottomNav button small{
   color:#17452f!important;font-size:10px!important;
   line-height:1.1!important;font-weight:800!important;
   text-transform:uppercase!important;letter-spacing:.35px!important;
 }
 :root[data-theme="christmas"] #bottomNav button.active,
 :root[data-theme="christmas"] #bottomNav button.active small,
 :root[data-theme="christmas"] #bottomNav button.active .nav-icon{
   color:#a8322c!important;
 }
 :root[data-theme="christmas"] #bottomNav button.active .nav-icon{
   transform:translateY(-1px)!important;
 }
 /* Mniejsze, węższe i niższe menu świąteczne po otwarciu. */
  :root[data-theme="christmas"] body.mobile-menu-open nav{
    left:16px!important;right:16px!important;top:58px!important;
    bottom:calc(94px + env(safe-area-inset-bottom))!important;
    width:auto!important;max-height:68vh!important;height:auto!important;
    border-radius:14px!important;padding:10px!important;
  }
  :root[data-theme="christmas"] body.mobile-menu-open nav button,
  :root[data-theme="christmas"] body.mobile-menu-open nav a{
    min-height:40px!important;padding:9px 11px!important;font-size:12px!important;
  }
  @media(max-width:520px){
    :root[data-theme="christmas"] body.mobile-menu-open nav{
      left:20px!important;right:20px!important;top:62px!important;
      bottom:calc(100px + env(safe-area-inset-bottom))!important;
      max-height:64vh!important;
    }
  }
  :root[data-theme="christmas"] #holidayDecor .holiday-tree{
   left:7px!important;bottom:calc(110px + env(safe-area-inset-bottom))!important;
   font-size:38px!important;line-height:1!important;
 }
}
@media(max-width:520px){
 :root[data-theme="christmas"] #bottomNav .nav-icon{width:34px!important;height:34px!important}
 :root[data-theme="christmas"] #bottomNav button small{font-size:9px!important}
}

/* Panel pojazdów według linii i historia dziennej pracy. */
.vehicle-lines-surface .small-note{margin:8px 0 12px}
.vehicle-line-grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(112px,1fr));gap:9px}
.vehicle-line-choice{min-width:0;min-height:62px;padding:10px;border:1px solid var(--line);border-radius:10px;background:var(--surface);color:var(--ink);text-align:left;display:flex;flex-direction:column;justify-content:center;gap:4px;cursor:pointer}
.vehicle-line-choice b{font-size:20px}
.vehicle-line-choice small{font-size:10px;color:var(--muted);overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.vehicle-history-heading{display:flex;align-items:center;gap:12px;flex-wrap:wrap;margin:8px 0 12px}
.vehicle-history-heading h3{margin:0;font-size:20px}
.vehicle-history-heading>span{margin-left:auto;color:var(--muted);font-size:12px}
.vehicle-history-list{display:grid;gap:9px}
.vehicle-history-card{padding:13px;border:1px solid var(--line);border-radius:10px;background:var(--surface)}
.vehicle-history-top,.vehicle-history-times{display:flex;justify-content:space-between;align-items:center;gap:10px}
.vehicle-history-top strong{font-size:18px}
.vehicle-history-live{color:#16834b;font-size:11px;font-weight:800}
.vehicle-history-ended{color:var(--muted);font-size:11px;font-weight:800}
.vehicle-history-duty{margin:5px 0 10px;font-size:13px;font-weight:700}
.vehicle-history-times{font-size:12px;color:var(--muted)}
.vehicle-history-times b{color:var(--ink);font-variant-numeric:tabular-nums}
:root[data-theme="christmas"] .vehicle-line-choice,:root[data-theme="christmas"] .vehicle-history-card{background:#174a30!important;color:#effff1!important;border-color:#326b48!important}
:root[data-theme="christmas"] .vehicle-history-times b{color:#effff1!important}
@media(max-width:520px){.vehicle-line-grid{grid-template-columns:repeat(2,minmax(0,1fr));gap:7px}.vehicle-line-choice{min-height:56px;padding:8px}.vehicle-line-choice b{font-size:18px}}

/* Stabilne przewijanie listy pojazdów na linii — również na iOS/Safari. */
#linia.active{
  display:block!important;
  height:100dvh;max-height:100dvh;
  overflow-y:auto!important;overflow-x:hidden!important;
  overscroll-behavior-y:contain;
  -webkit-overflow-scrolling:touch;
  padding-bottom:calc(132px + env(safe-area-inset-bottom))!important;
  scrollbar-gutter:stable;
}
#linia .vehicle-lines-surface{min-height:0;overflow:visible}
#linia #lineResults{min-height:0;overflow:visible}
#linia .vehicle-history-list{padding-bottom:18px}
#linia .vehicle-line-grid{padding-bottom:18px}
@media(max-width:850px){
  #linia.active{
    margin-left:0!important;
    padding:calc(76px + env(safe-area-inset-top)) 14px calc(132px + env(safe-area-inset-bottom))!important;
  }
  #linia .vehicle-lines-surface{padding:14px!important}
  :root[data-theme="christmas"] #bottomNav{
    height:calc(82px + env(safe-area-inset-bottom))!important;
    min-height:calc(82px + env(safe-area-inset-bottom))!important;
    padding:7px 5px calc(5px + env(safe-area-inset-bottom))!important;
  }
  :root[data-theme="christmas"] #bottomNav .nav-icon{
    width:30px!important;height:30px!important;
  }
  :root[data-theme="christmas"] #bottomNav button{gap:3px!important}
  :root[data-theme="christmas"] body.mobile-menu-open nav{
    top:calc(58px + env(safe-area-inset-top))!important;
    bottom:calc(90px + env(safe-area-inset-bottom))!important;
    max-height:calc(100dvh - 160px - env(safe-area-inset-top) - env(safe-area-inset-bottom))!important;
    overflow-y:auto!important;overflow-x:hidden!important;
    overscroll-behavior:contain;
    -webkit-overflow-scrolling:touch;
  }
  :root[data-theme="christmas"] #holidayDecor .holiday-tree{
    bottom:calc(88px + env(safe-area-inset-bottom))!important;
  }
}


/* Widok „Pojazdy na linii” wzorowany na przesłanym układzie Crystalbus. */
#linia .section-head{display:block;margin:0 0 14px;padding:12px 16px;background:#4b4b4b;color:#fff;text-align:center;border-radius:0}
#linia .section-head h2{font-size:22px;font-weight:750;color:#fff;margin:0}
#linia .section-head .hint{margin-top:7px;color:#e5e5e5;font-size:15px}
#linia>.vehicle-lines-surface{padding:14px!important;border-radius:0!important;background:#eee!important;border:1px solid #888!important;box-shadow:none!important}
#linia .vehicle-lines-surface>.toolbar{margin:0 0 10px}
#linia .vehicle-lines-surface>.toolbar input{max-width:none;border:1px solid #888;border-radius:0;background:#fff;color:#111}
#linia .vehicle-lines-surface>.small-note{display:none}
#linia .vehicle-line-grid{grid-template-columns:repeat(6,minmax(0,1fr));gap:0;border-top:1px solid #666;border-left:1px solid #666;background:#eee}
#linia .vehicle-line-choice{min-height:62px;padding:7px 2px;align-items:center;justify-content:center;gap:0;border:0;border-right:1px solid #666;border-bottom:1px solid #666;border-radius:0;background:#eee!important;color:#111!important;text-align:center}
#linia .vehicle-line-choice b{font-size:20px;font-weight:450}
#linia .vehicle-line-choice[data-line="J"],#linia .vehicle-line-choice[data-line="K"],#linia .vehicle-line-choice[data-line="R"],#linia .vehicle-line-choice[data-line="S"],#linia .vehicle-line-choice[data-line="X"],#linia .vehicle-line-choice[data-line="Z"]{color:#ed2525!important}
#linia .vehicle-line-choice[data-line="M32"]{color:#c51a91!important}
#linia .vehicle-line-choice[data-line="T8"],#linia .vehicle-line-choice[data-line="T9"]{color:#075ca7!important}
#linia .vehicle-line-choice:active{background:#d7e4f2!important}
#linia .vehicle-history-heading{display:grid;grid-template-columns:1fr auto;align-items:center;gap:8px;margin:0 0 10px;padding:0 0 8px;border-bottom:1px solid #777}
#linia .vehicle-history-heading h3{grid-column:1/-1;grid-row:1;text-align:center;font-size:26px;font-weight:500;color:#111;margin:0}
#linia .vehicle-history-heading>span{grid-column:2;grid-row:2;color:#333}
#linia .vehicle-lines-back{grid-column:1;grid-row:2;justify-self:start;padding:7px 9px;border:1px solid #777;border-radius:0;background:#fff;color:#222;font-size:11px;font-weight:800}
#linia .vehicle-history-table-wrap{width:100%;overflow-x:auto;border:1px solid #888;background:#fff}
#linia .vehicle-history-table{width:100%;min-width:0;border-collapse:collapse;table-layout:fixed;text-align:center;font-variant-numeric:tabular-nums}
#linia .vehicle-history-table th{padding:7px 3px;background:#fff;color:#111;border-bottom:1px solid #888;font-size:clamp(10px,2.7vw,15px);font-weight:850;letter-spacing:0}
#linia .vehicle-history-table thead tr:first-child th{font-size:clamp(14px,3.8vw,20px);padding:8px 2px}
#linia .vehicle-history-table td{padding:8px 2px;border-top:2px solid #3c7651;font-size:clamp(15px,4vw,22px);white-space:nowrap}
#linia .vehicle-history-table td.history-fleet{background:#c6101d;color:#fff;width:24%}
#linia .vehicle-history-table td.history-duty{background:#c6101d;color:#111;width:22%}
#linia .vehicle-history-table td:not(.history-fleet):not(.history-duty){background:#c6101d;color:#fff}
#linia .history-explanation{margin:9px 0 0;color:#333;font-size:11px}
@media(max-width:850px){
 main{overflow:hidden!important}
 #linia.active{position:absolute!important;inset:0!important;width:100%!important;height:100%!important;max-height:100%!important;margin:0!important;padding:0 0 calc(92px + env(safe-area-inset-bottom))!important;overflow-y:auto!important;overflow-x:hidden!important;-webkit-overflow-scrolling:touch!important;overscroll-behavior-y:contain}
 /* Nagłówek panelu i tabela mają identyczne boczne krawędzie. */
 #linia .section-head{width:calc(100% - 24px)!important;box-sizing:border-box!important;margin:0 12px 12px!important;padding:15px 12px}
 #linia>.vehicle-lines-surface{width:calc(100% - 24px)!important;box-sizing:border-box!important;margin:0 12px 14px!important;padding:10px!important}
 #linia .vehicle-history-heading,#linia .vehicle-history-table-wrap{width:100%;box-sizing:border-box}
 #linia .vehicle-line-grid{grid-template-columns:repeat(6,minmax(0,1fr))}
 #linia .vehicle-line-choice{min-height:58px}
 #linia .vehicle-history-heading h3{font-size:24px}
 #linia .vehicle-history-table td{padding:8px 1px;font-size:clamp(14px,4.2vw,21px)}
 #linia .vehicle-history-table th{font-size:clamp(9px,2.8vw,13px)}
 #linia .vehicle-history-table thead tr:first-child th{font-size:clamp(13px,3.7vw,19px)}
}
@media(max-width:380px){#linia .vehicle-line-choice b{font-size:17px}#linia .vehicle-history-table td{font-size:13px}}

/* Poprawki mobilne: pasek mapy, pierwotna nawigacja i przewijanie list pojazdów. */
@media(max-width:850px){
  #mapTopBar{background:#242627!important;background-color:#242627!important;background-image:none!important;border-bottom:1px solid #383a3b!important}
  #mapTopBar strong,#mapTopBar #openVehicleSearch{color:#f4f6f5!important}
  :root[data-theme="light"] #mapTopBar{background:#242627!important;background-color:#242627!important;background-image:none!important;border-bottom-color:#383a3b!important}
  :root[data-theme="light"] #mapTopBar strong,:root[data-theme="light"] #mapTopBar #openVehicleSearch{color:#f4f6f5!important}
  :root[data-theme="christmas"] #mapTopBar{background:#123d2b!important;background-color:#123d2b!important}
  #bottomNav{height:calc(72px + env(safe-area-inset-bottom))!important;min-height:72px!important;padding:5px 4px calc(5px + env(safe-area-inset-bottom))!important;background:#242627!important;background-image:none!important;border-top:1px solid #3b3e40!important;border-left:0!important;border-right:0!important;border-radius:0!important;box-shadow:0 -5px 22px #0005!important}
  #bottomNav button{flex:1!important;min-width:0!important;display:flex!important;flex-direction:column!important;align-items:center!important;justify-content:center!important;gap:4px!important;padding:0 2px!important;border:0!important;border-radius:8px!important;background:transparent!important;color:#aeb3b5!important;font-size:22px!important;font-weight:400!important}
  #bottomNav button small{color:inherit!important;font-size:10px!important;line-height:1.1!important;font-weight:400!important;letter-spacing:0!important;text-transform:none!important}
  #bottomNav button.active,#bottomNav button.active small,#bottomNav button.active .nav-icon{color:#16a36b!important}
  #bottomNav .nav-icon{width:30px!important;height:30px!important;display:grid!important;place-items:center!important;filter:none!important}
  #bottomNav .nav-icon svg{width:100%!important;height:100%!important}
  :root[data-theme="christmas"] #bottomNav{background:#242627!important;background-image:none!important;border-top:1px solid #3b3e40!important;height:calc(72px + env(safe-area-inset-bottom))!important;padding:5px 4px calc(5px + env(safe-area-inset-bottom))!important}
  :root[data-theme="christmas"] #bottomNav button,:root[data-theme="christmas"] #bottomNav button small,:root[data-theme="christmas"] #bottomNav .nav-icon{color:#aeb3b5!important}
  :root[data-theme="christmas"] #bottomNav button.active,:root[data-theme="christmas"] #bottomNav button.active small,:root[data-theme="christmas"] #bottomNav button.active .nav-icon{color:#16a36b!important}
  #wyjechalo.active{display:block!important;position:absolute!important;inset:0!important;width:100%!important;height:100%!important;max-height:100%!important;margin:0!important;padding:calc(76px + env(safe-area-inset-top)) 14px calc(100px + env(safe-area-inset-bottom))!important;overflow-y:auto!important;overflow-x:hidden!important;-webkit-overflow-scrolling:touch!important;overscroll-behavior-y:contain!important}
  #wyjechalo .surface{min-height:0;overflow:visible}
  #wyjechalo .table-wrap{max-width:100%;overflow-x:auto;-webkit-overflow-scrolling:touch}
  #wyjechalo .departed-carrier-tabs{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:10px;margin:0 0 14px}
  #wyjechalo .departed-carrier-tabs button{min-width:0;min-height:64px;border:0;border-radius:0;background:#bd101b;color:#fff;font-size:clamp(16px,4.2vw,24px);font-weight:600;padding:10px 5px}
  #wyjechalo .departed-carrier-tabs button.active{background:#a90d17;box-shadow:inset 0 -4px 0 #f1c7c9}
  #wyjechalo .departed-table-wrap{width:100%;overflow-x:auto;-webkit-overflow-scrolling:touch}
  #wyjechalo .departed-table{width:100%;min-width:360px;border-collapse:collapse;table-layout:fixed;color:var(--text)}
  #wyjechalo .departed-table th{background:var(--surface);font-size:clamp(13px,3.4vw,17px);font-weight:800;text-align:center;padding:9px 4px;border-bottom:2px solid var(--border)}
  #wyjechalo .departed-table td{padding:8px 4px;text-align:center;border-bottom:2px solid var(--border);font-size:clamp(16px,4vw,21px);font-variant-numeric:tabular-nums}
  #wyjechalo .departed-table tbody tr:nth-child(odd){background:color-mix(in srgb,var(--text) 8%,var(--surface))}
  #wyjechalo .departed-table tbody tr:nth-child(even){background:color-mix(in srgb,var(--text) 3%,var(--surface))}
  #wyjechalo .departed-table .history-fleet{color:#bd302b;font-weight:600}
  #wyjechalo .departed-table .departed-vehicle{border:0;background:none;color:inherit;font:inherit;padding:0}
  #wyjechalo .departed-table .departed-vehicle:active{opacity:.65}
}



/* Logo Transportie na górnym pasku mapy */
#mapTopBar{position:relative!important}
#mapTopBar .map-brand-logo{position:absolute!important;left:16px!important;top:50%!important;transform:translateY(-50%)!important;display:grid!important;place-items:center!important;width:34px!important;height:34px!important;font-size:25px!important;line-height:1!important;z-index:2!important;pointer-events:none!important}
#mapTopBar strong{font-weight:850!important;letter-spacing:.35px!important}
@media(max-width:850px){#mapTopBar .map-brand-logo{left:14px!important;width:32px!important;height:32px!important;font-size:24px!important}}

/* Kompaktowe menu Transportie — mniej szerokie i niższe */
@media(min-width:851px){
  nav{width:250px!important;padding:12px!important;gap:5px!important}
  nav button,nav a{padding:10px 11px!important;font-size:12px!important}
  .nav-brand{gap:9px!important;padding:6px 7px 12px!important}
  .nav-brand-icon{width:34px!important;height:34px!important;font-size:19px!important}
  .nav-brand strong{font-size:15px!important}
  section:not(#mapa).active{margin-left:278px!important}
}
@media(max-width:850px){
  body.mobile-menu-open nav{
    left:18px!important;right:18px!important;top:calc(54px + env(safe-area-inset-top))!important;
    bottom:calc(96px + env(safe-area-inset-bottom))!important;
    width:auto!important;height:auto!important;max-height:66vh!important;
    padding:9px!important;gap:4px!important;border-radius:13px!important;
  }
  body.mobile-menu-open nav .nav-brand{gap:8px!important;padding:5px 6px 9px!important;margin-bottom:2px!important}
  body.mobile-menu-open nav .nav-brand-icon{width:32px!important;height:32px!important;font-size:18px!important}
  body.mobile-menu-open nav .nav-brand strong{font-size:14px!important}
  body.mobile-menu-open nav .nav-brand small{font-size:9px!important}
  body.mobile-menu-open nav button,body.mobile-menu-open nav a{
    min-height:36px!important;padding:8px 10px!important;font-size:12px!important;gap:8px!important;
  }
  body.mobile-menu-open nav .nav-instagram{padding:8px 8px!important;margin-top:5px!important;font-size:11px!important}
}


#mapTopBar{
 position:fixed!important;z-index:4305!important;
 top:env(safe-area-inset-top,0px)!important;left:0!important;right:0!important;
 width:100%!important;height:56px!important;min-height:56px!important;
 display:flex!important;align-items:center!important;justify-content:flex-start!important;
 padding:0 18px 0 62px!important;margin:0!important;transform:none!important;
 background:#242627!important;background-image:none!important;
 border:0!important;border-bottom:1px solid #383a3b!important;border-radius:0!important;
 box-shadow:0 2px 8px #0003!important;visibility:visible!important;opacity:1!important;
 pointer-events:none!important;
}
#mapTopBar .map-brand-logo{
 position:absolute!important;left:16px!important;top:50%!important;transform:translateY(-50%)!important;
 display:grid!important;place-items:center!important;width:34px!important;height:34px!important;
 font-size:25px!important;line-height:1!important;visibility:visible!important;opacity:1!important;
}
#mapTopBar strong{
 position:static!important;left:auto!important;top:auto!important;transform:none!important;
 display:block!important;margin:0!important;padding:0!important;
 color:#f4f6f5!important;font-size:19px!important;line-height:1!important;
 font-weight:800!important;letter-spacing:.2px!important;white-space:nowrap!important;
}
:root[data-theme="light"] #mapTopBar{background:#242627!important;border-bottom-color:#383a3b!important}
:root[data-theme="christmas"] #mapTopBar{background:#123d2b!important;background-image:none!important;border-bottom-color:#285d40!important}
:root[data-theme="christmas"] #mapTopBar strong{color:#effff2!important}
@media(max-width:850px){
 #mapTopBar{top:env(safe-area-inset-top,0px)!important;height:56px!important;min-height:56px!important;padding-left:60px!important}
 #mapTopBar .map-brand-logo{left:14px!important;width:32px!important;height:32px!important;font-size:24px!important}
 #mapTopBar strong{font-size:19px!important}
}


/* Finalne ustawienia: czytelny pasek Transportie i niższe menu. */
#mapTopBar{
 position:fixed!important;z-index:9999!important;
 top:env(safe-area-inset-top,0px)!important;left:0!important;right:0!important;
 display:flex!important;visibility:visible!important;opacity:1!important;
 align-items:center!important;justify-content:flex-start!important;
 width:100%!important;height:54px!important;min-height:54px!important;
 box-sizing:border-box!important;padding:0 16px 0 58px!important;margin:0!important;
 transform:none!important;background:#242627!important;background-image:none!important;
 border:0!important;border-bottom:1px solid #3b4140!important;border-radius:0!important;
 box-shadow:0 2px 9px #0004!important;pointer-events:none!important;
}
#mapTopBar .map-brand-logo{
 position:absolute!important;left:14px!important;top:50%!important;
 transform:translateY(-50%)!important;display:grid!important;place-items:center!important;
 width:32px!important;height:32px!important;font-size:23px!important;line-height:1!important;
 visibility:visible!important;opacity:1!important;
}
#mapTopBar strong{
 position:static!important;display:block!important;visibility:visible!important;opacity:1!important;
 margin:0!important;padding:0!important;transform:none!important;
 color:#f4f6f5!important;font-size:19px!important;line-height:1!important;
 font-weight:800!important;letter-spacing:.2px!important;white-space:nowrap!important;
}
:root[data-theme="light"] #mapTopBar{background:#242627!important;border-bottom-color:#3b4140!important}
:root[data-theme="light"] #mapTopBar strong{color:#f4f6f5!important}
:root[data-theme="christmas"] #mapTopBar{background:#123d2b!important;border-bottom-color:#285d40!important}
:root[data-theme="christmas"] #mapTopBar strong{color:#effff2!important}
@media(max-width:850px){
 #mapTopBar{height:54px!important;min-height:54px!important;padding-left:56px!important}
 #mapTopBar .map-brand-logo{left:12px!important;width:31px!important;height:31px!important}
 #mapTopBar strong{font-size:19px!important}
 body.mobile-menu-open nav{
  top:calc(env(safe-area-inset-top,0px) + 62px)!important;
  bottom:calc(94px + env(safe-area-inset-bottom))!important;
  max-height:52vh!important;height:auto!important;
  padding:8px!important;gap:3px!important;
 }
 body.mobile-menu-open nav button,body.mobile-menu-open nav a{
  min-height:34px!important;padding:7px 9px!important;font-size:12px!important;
 }
}
@media(min-width:851px){
 body:not(.menu-closed) nav{max-height:76vh!important;overflow-y:auto!important}
}

/* Naprawa górnej strefy i mobilnego menu: nadpisanie reguł menu-closed. */
html{background:#242627!important;min-height:100%!important}
body{background:#242627!important}
@media(max-width:850px){
 html,body{background:#242627!important}
 #mapTopBar{
  top:0!important;left:0!important;right:0!important;
  height:calc(54px + env(safe-area-inset-top,0px))!important;
  min-height:calc(54px + env(safe-area-inset-top,0px))!important;
  padding:env(safe-area-inset-top,0px) 16px 0 56px!important;
  background:#242627!important;background-image:none!important;
  z-index:99999!important;display:flex!important;visibility:visible!important;opacity:1!important;
 }
 #mapTopBar .map-brand-logo{top:calc(env(safe-area-inset-top,0px) + 27px)!important}
 #mapTopBar strong{display:block!important;visibility:visible!important;color:#f4f6f5!important}
 body.mobile-menu-open nav{
  display:flex!important;visibility:visible!important;opacity:1!important;
  transform:none!important;pointer-events:auto!important;
  position:fixed!important;z-index:99990!important;
  left:10px!important;right:10px!important;
  top:calc(env(safe-area-inset-top,0px) + 64px)!important;
  bottom:calc(82px + env(safe-area-inset-bottom,0px))!important;
  width:auto!important;height:auto!important;
  max-height:calc(100dvh - env(safe-area-inset-top,0px) - env(safe-area-inset-bottom,0px) - 154px)!important;
  min-height:0!important;overflow-y:auto!important;overflow-x:hidden!important;
  padding:8px!important;gap:3px!important;flex-direction:column!important;
  border-radius:12px!important;background:rgba(25,27,28,.98)!important;
 }
 body.mobile-menu-open nav .nav-brand{
  display:flex!important;flex:0 0 auto!important;
  padding:3px 6px 7px!important;margin:0 0 2px!important;gap:7px!important;
 }
 body.mobile-menu-open nav .nav-brand-icon{width:28px!important;height:28px!important;font-size:16px!important}
 body.mobile-menu-open nav .nav-brand strong{font-size:13px!important}
 body.mobile-menu-open nav .nav-brand small{font-size:9px!important}
 body.mobile-menu-open nav button,body.mobile-menu-open nav a{
  display:flex!important;flex:0 0 auto!important;width:100%!important;
  min-height:30px!important;height:30px!important;
  padding:5px 8px!important;font-size:11px!important;line-height:1.15!important;
  gap:7px!important;white-space:normal!important;
 }
 body.mobile-menu-open nav .nav-instagram{
  min-height:29px!important;height:29px!important;padding:5px 8px!important;
  margin-top:3px!important;font-size:10px!important;
 }
}

/* Pasek marki jako bezpośrednie dziecko body — poza sekcją mapy i jej stacking context. */
html,body{background:#242627!important}
#mapTopBar{
 position:fixed!important;inset:0 0 auto 0!important;
 z-index:2147483000!important;display:flex!important;
 align-items:center!important;justify-content:flex-start!important;
 width:100%!important;height:58px!important;min-height:58px!important;
 box-sizing:border-box!important;margin:0!important;
 padding:0 16px 0 58px!important;
 background:#242627!important;background-image:none!important;
 border:0!important;border-bottom:1px solid #414746!important;
 border-radius:0!important;box-shadow:0 2px 10px rgba(0,0,0,.28)!important;
 transform:none!important;visibility:visible!important;opacity:1!important;
 pointer-events:none!important;
}
#mapTopBar .map-brand-logo{
 position:absolute!important;left:13px!important;top:50%!important;
 transform:translateY(-50%)!important;display:grid!important;
 place-items:center!important;width:32px!important;height:32px!important;
 font-size:24px!important;line-height:1!important;
 z-index:10!important;overflow:visible!important;
}
#mapTopBar .map-brand-logo .transportie-logo-img{
 position:relative!important;z-index:11!important;display:block!important;
 width:100%!important;height:100%!important;object-fit:cover!important;
}
#mapTopBar strong{
 display:block!important;visibility:visible!important;opacity:1!important;
 margin:0!important;padding:0!important;color:#f4f6f5!important;
 font-size:20px!important;font-weight:850!important;line-height:1!important;
 letter-spacing:.2px!important;white-space:nowrap!important;
}
:root[data-theme="christmas"] #mapTopBar{background:#123d2b!important;border-bottom-color:#285d40!important}
:root[data-theme="christmas"] #mapTopBar strong{color:#effff2!important}
@media(max-width:850px){
 html,body{background:#242627!important}
 #mapTopBar{
  top:0!important;height:calc(58px + env(safe-area-inset-top,0px))!important;
  min-height:calc(58px + env(safe-area-inset-top,0px))!important;
  padding:env(safe-area-inset-top,0px) 16px 0 58px!important;
 }
 #mapTopBar .map-brand-logo{top:calc(env(safe-area-inset-top,0px) + 29px)!important}
 body.mobile-menu-open nav{z-index:2147482000!important;top:calc(env(safe-area-inset-top,0px) + 66px)!important}
}

/* Tablica odjazdów przystanku — układ kart jak na przykładzie. */
#odjazdy{min-height:0}
#odjazdy .stop-departure-card{min-height:0;padding:16px;overflow:visible}
#odjazdy #stopSearch{width:100%;min-height:48px;margin:8px 0 10px;font-size:16px}
#odjazdy #stopSearchResults{max-height:34vh;overflow-y:auto;overflow-x:hidden;-webkit-overflow-scrolling:touch;overscroll-behavior:contain}
#odjazdy .stop-search-results button{display:block;width:100%;min-height:44px;text-align:left;padding:11px 13px;border:0;border-bottom:1px solid var(--line);background:transparent;color:var(--ink);font-size:15px}
#odjazdy .stop-search-results button.stop-board-change{width:auto;min-height:34px;margin:2px 0 12px;padding:7px 12px;border:1px solid var(--line);border-radius:8px;font-size:13px}
#odjazdy .stop-board-heading{display:flex;align-items:center;justify-content:space-between;gap:12px;margin:20px 0 8px}
#odjazdy .stop-board-heading small{display:block;font-size:11px;letter-spacing:1px;color:var(--muted);font-weight:800}
#odjazdy .stop-board-heading h3{margin:4px 0 0;font-size:22px;line-height:1.2}
#odjazdy .stop-board-live{display:flex;align-items:center;gap:6px;white-space:nowrap;font-size:12px;color:#15966a;font-weight:700}
#odjazdy .stop-board-live i{width:8px;height:8px;border-radius:50%;background:#20bd7b;display:inline-block}
#odjazdy .stop-board-updated{font-size:12px;color:var(--muted);margin:8px 0 14px}
#odjazdy .stop-board-list{display:flex;flex-direction:column;gap:12px;min-width:0}
#odjazdy .stop-board-vehicle{border:3px solid #bd5555;border-radius:0;padding:12px 13px;background:var(--surface);color:var(--ink);min-width:0}
#odjazdy .stop-board-route{text-align:center;font-size:16px;line-height:1.35;margin:0 0 9px;overflow-wrap:anywhere}
#odjazdy .stop-board-route span{color:var(--muted)}
#odjazdy .stop-board-route b,#odjazdy .stop-board-route strong{font-size:19px}
#odjazdy .stop-board-info{display:flex;align-items:center;justify-content:space-between;gap:12px;padding:5px 0;font-size:15px}
#odjazdy .stop-board-info b{font-size:16px;text-align:right}
#odjazdy .stop-board-model{text-align:center;color:var(--muted);font-size:14px;padding:3px 0 7px}
#odjazdy .stop-board-delay{text-align:right;font-size:12px;color:var(--muted);padding-top:4px}
#odjazdy .selected-stop-departures{min-width:0;overflow:visible}
#odjazdy .stop-board-list,#odjazdy .selected-stop-departures{touch-action:pan-y}
@media(max-width:850px){
 #odjazdy .stop-departure-card{padding:12px}
 #odjazdy .stop-board-vehicle{padding:10px;border-width:3px}
 #odjazdy .stop-board-route{font-size:14px}
 #odjazdy .stop-board-route b,#odjazdy .stop-board-route strong{font-size:17px}
 #odjazdy .stop-board-info{font-size:14px}
 #odjazdy .stop-board-info b{font-size:15px}
}

/* Panel odjazdów: przewijanie całej zakładki i czytelne numery słupków 01/02. */
html,body{overscroll-behavior-y:auto}
#odjazdy.active{
 display:block!important;position:relative!important;
 height:auto!important;min-height:100dvh!important;max-height:none!important;
 overflow-y:visible!important;overflow-x:hidden!important;
 padding:18px 14px calc(110px + env(safe-area-inset-bottom,0px))!important;
 box-sizing:border-box!important;touch-action:pan-y!important;
}
#odjazdy .stop-departure-card{height:auto!important;max-height:none!important;min-height:0!important;overflow:visible!important}
#odjazdy #stopSearchResults{max-height:42dvh!important;overflow-y:auto!important;overflow-x:hidden!important;-webkit-overflow-scrolling:touch!important;touch-action:pan-y!important}
#odjazdy .stop-search-option{display:flex!important;align-items:center!important;justify-content:space-between!important;gap:12px!important;text-align:left!important}
#odjazdy .stop-platform-badge{flex:0 0 auto!important;display:inline-flex!important;align-items:center!important;justify-content:center!important;min-width:34px!important;padding:4px 8px!important;border-radius:7px!important;background:var(--blue-soft,#e8eef8)!important;color:var(--ink)!important;font-size:13px!important;font-weight:800!important}
#odjazdy .selected-stop-departures{overflow:visible!important;max-height:none!important}
#odjazdy .stop-board-list{overflow:visible!important;max-height:none!important;touch-action:pan-y!important}
@media(max-width:850px){
 #odjazdy.active{padding:14px 10px calc(125px + env(safe-area-inset-bottom,0px))!important}
 #odjazdy .stop-departure-card{padding:12px!important}
}

/* Naprawa przewijania panelu odjazdów na iOS i Androidzie. */
#odjazdy.active{
 display:block!important;
 position:relative!important;
 height:auto!important;min-height:100vh!important;max-height:none!important;
 overflow:visible!important;overflow-x:hidden!important;
 touch-action:pan-y!important;
}
#odjazdy .stop-departure-card,
#odjazdy .selected-stop-departures,
#odjazdy .stop-board-list,
#odjazdy #stopSearchResults{
 height:auto!important;max-height:none!important;
 overflow:visible!important;overflow-x:hidden!important;
 -webkit-overflow-scrolling:touch!important;
 touch-action:pan-y!important;
}
@media(max-width:850px){
 body:has(#odjazdy.active){overflow:hidden!important}
 #odjazdy.active{
  position:fixed!important;
  top:calc(58px + env(safe-area-inset-top,0px))!important;
  right:0!important;bottom:calc(66px + env(safe-area-inset-bottom,0px))!important;
  left:0!important;width:100%!important;
  height:auto!important;min-height:0!important;max-height:none!important;
  box-sizing:border-box!important;
  overflow-y:scroll!important;overflow-x:hidden!important;
  -webkit-overflow-scrolling:touch!important;
  overscroll-behavior-y:contain!important;
  touch-action:pan-y!important;
  padding:14px 10px 30px!important;
  z-index:20!important;
 }
 #odjazdy.active .section-head{margin-top:0!important}
 #odjazdy.active .stop-departure-card{margin-bottom:20px!important}
 #odjazdy.active #stopSearchResults{padding-bottom:8px!important}
}

/* Wyszukiwarka pojazdów: pole bezpośrednio pod nagłówkiem sekcji, nie przyklejone do mapy. */
#wyszukiwarka #mapVehicleSearchPanel{
  position:relative!important;
  top:auto!important;right:auto!important;bottom:auto!important;left:auto!important;
  transform:none!important;
  width:100%!important;max-width:760px!important;
  margin:0 auto!important;
  padding:12px!important;
  z-index:1!important;
  border-radius:14px!important;
  box-shadow:0 8px 24px rgba(0,0,0,.18)!important;
}
#wyszukiwarka .section-head{
  display:block!important;
  margin:8px 0 12px!important;
}
#wyszukiwarka .map-search-input-wrap{
  width:100%!important;
  min-height:46px!important;
  padding:0 10px!important;
  gap:10px!important;
  border-radius:10px!important;
}
#wyszukiwarka .map-search-input-wrap input{
  min-width:0!important;
  width:100%!important;
  height:44px!important;
  padding:10px 0!important;
  font-size:15px!important;
}
#wyszukiwarka #mapVehicleSearchResults{
  max-height: min(58vh,560px)!important;
  overflow-y:auto!important;
  overscroll-behavior:contain;
  -webkit-overflow-scrolling:touch;
}
@media(max-width:850px){
  #wyszukiwarka #mapVehicleSearchPanel{
    width:100%!important;max-width:none!important;
    margin:0!important;padding:9px!important;
  }
  #wyszukiwarka .map-search-input-wrap input{font-size:14px!important}
}

/* Spójne, właściwe logo Transportie zamiast emoji. */
.transportie-logo-img{display:block;width:100%;height:100%;object-fit:contain;border-radius:10px}
#mapTopBar .map-brand-logo{width:36px!important;height:36px!important;font-size:0!important;overflow:hidden;border-radius:9px}
#mapTopBar .map-brand-logo .transportie-logo-img{width:100%;height:100%;object-fit:cover}
header .logo{background:none!important;box-shadow:none!important}
header .logo .transportie-logo-img{width:46px;height:46px;object-fit:cover;border-radius:15px}
nav .nav-brand-icon{background:transparent!important}
nav .nav-brand-icon .transportie-logo-img{width:39px;height:39px;object-fit:cover;border-radius:11px}
/* Motyw świąteczny: logo pozostaje na wierzchu zielonego paska, nie pod nim. */
@media(max-width:850px){
 :root[data-theme="christmas"] #mapTopBar{
  position:fixed!important;top:0!important;left:0!important;right:0!important;
  box-sizing:border-box!important;
  height:calc(58px + env(safe-area-inset-top,0px))!important;
  min-height:calc(58px + env(safe-area-inset-top,0px))!important;
  padding:env(safe-area-inset-top,0px) 16px 0 58px!important;
  overflow:visible!important;isolation:isolate!important;
 }
 :root[data-theme="christmas"] #mapTopBar{
  display:flex!important;flex-direction:row!important;
  align-items:center!important;justify-content:flex-start!important;
  padding-left:13px!important;
 }
 :root[data-theme="christmas"] #mapTopBar .map-brand-logo{
  position:relative!important;left:auto!important;right:auto!important;
  top:auto!important;bottom:auto!important;transform:none!important;
  flex:0 0 34px!important;width:34px!important;height:34px!important;
  margin:0 11px 0 0!important;
  display:grid!important;place-items:center!important;
  z-index:2147483001!important;visibility:visible!important;opacity:1!important;
 }
 :root[data-theme="christmas"] #mapTopBar .map-brand-logo .transportie-logo-img{
  display:block!important;width:100%!important;height:100%!important;
  object-fit:cover!important;visibility:visible!important;opacity:1!important;
 }
}


/* Motyw świąteczny: logo pozostaje wewnątrz górnego paska,
   obok nazwy Transportie. Nie pozycjonujemy go fixed, bo na iOS safe-area
   powodowała jego uciekanie poza widoczny obszar paska. */
@media(max-width:850px){
 :root[data-theme="christmas"] #mapTopBar .map-brand-logo{
  position:relative!important;
  inset:auto!important;
  transform:none!important;
  flex:0 0 36px!important;
  width:36px!important;height:36px!important;
  margin:0 11px 0 0!important;padding:0!important;
  display:grid!important;place-items:center!important;
  z-index:2!important;
  visibility:visible!important;opacity:1!important;overflow:hidden!important;
 }
 :root[data-theme="christmas"] #mapTopBar .map-brand-logo .transportie-logo-img{
  display:block!important;width:100%!important;height:100%!important;
  object-fit:cover!important;visibility:visible!important;opacity:1!important;
 }
}


/* Rozkłady jazdy — przeglądarka linii w stylu tablic ZTM */
.schedule-browser{padding:clamp(12px,2vw,22px);overflow:visible}.schedule-toolbar{display:grid;grid-template-columns:minmax(150px,220px) minmax(180px,1fr);gap:14px;align-items:end;margin-bottom:18px}.schedule-toolbar input{width:100%;min-height:44px;margin-top:6px}.schedule-line-groups{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));align-items:start;gap:16px}.schedule-line-group{min-width:0}.schedule-line-grid{grid-template-columns:repeat(auto-fill,minmax(54px,1fr));gap:7px}.schedule-line-group h3{display:flex;align-items:center;gap:10px;font-size:18px;margin:0 0 12px}.schedule-type-icon{width:38px;height:38px;border-radius:50%;display:grid;place-items:center;background:#2563a6;color:#fff;font-size:11px;font-weight:900;flex:none}.schedule-type-icon.tram{border-radius:7px;background:#b91c1c}.schedule-line-grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(68px,1fr));gap:9px}.schedule-line-button{min-height:62px;border:1px solid var(--line);border-radius:9px;background:var(--surface);color:var(--ink);font-size:19px;font-weight:650;cursor:pointer;transition:border-color .15s,background .15s}.schedule-line-button:hover,.schedule-line-button.selected{border:2px solid var(--blue);background:var(--blue-soft)}.schedule-line-button.has-alert{border:2px solid #c51616}.schedule-line-button.has-alert.selected{border-color:#c51616}.schedule-line-button small{display:block;font-size:9px;color:var(--muted);font-weight:600;margin-top:2px}.schedule-back{border:0;background:transparent;color:var(--blue);font:inherit;font-weight:700;padding:8px 0;cursor:pointer}.schedule-line-title{display:flex;align-items:center;gap:12px;flex-wrap:wrap;margin:14px 0}.schedule-line-title h3{font-size:24px;margin:0}.schedule-date-label{color:var(--muted);font-size:12px}.schedule-direction{padding:14px 0;border-top:1px solid var(--line)}.schedule-direction h4{font-size:17px;margin:0 0 10px}.schedule-course{border:1px solid var(--line);border-radius:9px;margin:8px 0;overflow:hidden}.schedule-course summary{padding:12px 14px;background:var(--surface);cursor:pointer}.schedule-course[open] summary{border-bottom:1px solid var(--line)}.schedule-stop-list{padding:8px 14px}.schedule-stop-row{font-size:14px;padding:9px 0}@media(max-width:600px){.schedule-toolbar{grid-template-columns:1fr 1fr;gap:8px}.schedule-line-groups{grid-template-columns:repeat(2,minmax(0,1fr));gap:10px}.schedule-line-group h3{font-size:14px;gap:6px}.schedule-type-icon{width:30px;height:30px;font-size:9px}.schedule-line-grid{grid-template-columns:repeat(2,minmax(0,1fr));gap:6px}.schedule-line-button{min-height:52px;font-size:17px}.schedule-browser{padding:12px}.schedule-line-title h3{font-size:21px}}

/* Rozkłady: przewijanie całego panelu niezależnie od mapy i dolnego menu */
@media(max-width:850px){
 body:has(#rozklady.active){overflow:hidden!important;height:100dvh!important;}
 #rozklady.active{
  display:block!important;position:fixed!important;
  top:calc(58px + env(safe-area-inset-top,0px))!important;
  right:0!important;bottom:calc(66px + env(safe-area-inset-bottom,0px))!important;left:0!important;
  width:100%!important;height:auto!important;min-height:0!important;max-height:none!important;
  margin:0!important;padding:104px 12px 28px!important;box-sizing:border-box!important;
  overflow-x:hidden!important;overflow-y:scroll!important;
  -webkit-overflow-scrolling:touch!important;overscroll-behavior-y:contain!important;
  touch-action:pan-y!important;scrollbar-width:thin!important;
  z-index:20!important;
 }
 #rozklady .section-head{position:fixed!important;top:calc(58px + env(safe-area-inset-top,0px))!important;left:0!important;right:0!important;width:auto!important;z-index:80!important;background:var(--bg)!important;margin:0!important;padding:14px 12px 12px!important;min-height:0!important;box-sizing:border-box!important;box-shadow:0 2px 8px rgba(0,0,0,.12)!important;}
 #rozklady .schedule-toolbar{position:static!important;top:auto!important;z-index:auto!important;align-items:start!important;background:transparent!important;padding:0!important;margin:0 0 14px!important;border:0!important;}
 #rozklady .schedule-toolbar.schedule-view-hidden{display:grid!important;grid-template-columns:minmax(0,1fr)!important;}
 #rozklady .schedule-toolbar.schedule-view-hidden .schedule-search{display:none!important;}
 #rozklady .schedule-toolbar input{min-width:0!important;}
 #rozklady .schedule-directions-grid{grid-template-columns:repeat(2,minmax(0,1fr))!important;align-items:start!important;}
 #rozklady .schedule-browser{display:block!important;overflow:visible!important;height:auto!important;min-height:0!important;margin:0 0 16px!important;}
 #rozklady #routeSearchResults,#rozklady #selectedLineSchedule{display:block!important;overflow:visible!important;height:auto!important;max-height:none!important;min-height:0!important;}
 #rozklady .schedule-line-groups{padding-bottom:18px!important;}
 #rozklady .schedule-line-button{position:relative!important;z-index:2!important;pointer-events:auto!important;touch-action:manipulation!important;}
}
@media(min-width:851px){
 #rozklady.active{display:block!important;position:fixed!important;top:58px!important;right:0!important;bottom:0!important;left:0!important;overflow-y:auto!important;overflow-x:hidden!important;padding:18px 24px 28px!important;box-sizing:border-box!important;}
}

/* Naprawa: karty kierunków są elementami section, więc nadpisujemy globalne section{display:none}. */
#rozklady .schedule-direction-card{display:block!important;visibility:visible!important;position:relative!important;pointer-events:auto!important;}
#rozklady .schedule-stop-buttons{position:relative!important;z-index:2!important;}
#rozklady .schedule-stop-choice{display:block!important;position:relative!important;z-index:3!important;pointer-events:auto!important;touch-action:manipulation!important;cursor:pointer!important;}
#rozklady .schedule-line-button{pointer-events:auto!important;touch-action:manipulation!important;cursor:pointer!important;}

/* Osobne ekrany rozkładów: linie → przystanki → godziny. */
#rozklady .schedule-toolbar.schedule-view-hidden,
#rozklady #routeSearchResults.schedule-view-hidden{display:none!important;}
#rozklady #selectedLineSchedule{display:block;min-height:0;}
#rozklady #selectedLineSchedule.schedule-view-hidden{display:none!important;}
/* Rozkład minutowy: dwa kierunki, lista przystanków i godziny z minutami ZTM. */
.schedule-directions-grid{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:14px;align-items:start}
.schedule-direction-card{min-width:0;padding:13px;border:1px solid var(--line);border-radius:10px;background:var(--surface)}
.schedule-direction-card h4{margin:0 0 10px;font-size:15px;line-height:1.35}
.schedule-stop-buttons{display:flex;flex-direction:column;gap:5px}
.schedule-stop-choice{width:100%;min-height:39px;padding:8px 10px;text-align:left;border:1px solid transparent;border-radius:7px;background:transparent;color:var(--ink);font:inherit;font-size:13px;cursor:pointer}
.schedule-stop-choice:hover,.schedule-stop-choice.selected{border-color:var(--blue);background:var(--blue-soft)}
.schedule-stop-minutes{margin-top:16px;padding:14px;border:1px solid var(--line);border-radius:10px;background:var(--surface)}
.schedule-stop-heading{display:flex;justify-content:space-between;align-items:center;gap:12px;margin-bottom:12px}
.schedule-stop-heading small{display:block;color:var(--muted);font-size:10px;font-weight:800;letter-spacing:.8px}
.schedule-stop-heading h4{margin:4px 0;font-size:18px}
.schedule-stop-heading span{color:var(--muted);font-size:12px}
.schedule-stop-heading>b{flex:none;color:var(--muted);font-size:11px}
.schedule-minute-board{display:flex;flex-direction:column;gap:7px}
.schedule-hour-row{display:grid;grid-template-columns:48px minmax(0,1fr);align-items:center;gap:10px;padding:7px 0;border-bottom:1px solid var(--line)}
.schedule-hour{font-size:25px;line-height:1;font-weight:850;font-variant-numeric:tabular-nums}
.schedule-minute-list{display:flex;flex-wrap:wrap;gap:6px}
.schedule-minute{display:inline-flex;align-items:center;justify-content:center;min-width:34px;min-height:31px;padding:4px 7px;border-radius:6px;background:var(--blue-soft);color:var(--ink);font-size:14px;font-weight:700;font-variant-numeric:tabular-nums}
@media(max-width:600px){.schedule-directions-grid{grid-template-columns:repeat(2,minmax(0,1fr));gap:7px}.schedule-direction-card{padding:8px}.schedule-direction-card h4{font-size:13px;overflow-wrap:anywhere}.schedule-stop-choice{min-height:42px;padding:7px 6px;font-size:12px;line-height:1.3;overflow-wrap:anywhere}.schedule-stop-heading h4{font-size:16px}.schedule-hour-row{grid-template-columns:42px minmax(0,1fr);gap:8px}.schedule-hour{font-size:23px}.schedule-minute{min-width:32px;min-height:30px;font-size:13px}}

/* Globalne przewijanie pionowe wszystkich ekranów aplikacji.
   Mapa pozostaje nieruchoma; aktywna zakładka dostaje własny obszar scrolla. */
section:not(#mapa).active{
 display:block!important;
 min-height:0!important;
 max-height:100%!important;
 overflow-x:hidden!important;
 overflow-y:auto!important;
 -webkit-overflow-scrolling:touch!important;
 overscroll-behavior-y:contain!important;
 scrollbar-width:thin;
 touch-action:pan-y;
}
section:not(#mapa).active *{
 overscroll-behavior-x:contain;
}
@media(max-width:850px){
 main{min-height:0!important;overflow:hidden!important;}
 section:not(#mapa).active{
  height:100%!important;
  max-height:100%!important;
  padding-bottom:calc(96px + env(safe-area-inset-bottom))!important;
  scroll-padding-top:12px;
 }
 section:not(#mapa).active .table-wrap,
 section:not(#mapa).active .schedule-browser{
  max-width:100%;
 }
}
@media(min-width:851px){
 section:not(#mapa).active{
  max-height:calc(100dvh - 72px)!important;
  padding-bottom:36px!important;
 }
}


/* Stała nawigacja: dostęp do menu i powrót z każdego panelu. */
#panelBack{display:none;position:fixed;z-index:5305;top:12px;left:12px;width:36px;height:36px;padding:0;border:1px solid #414548;border-radius:10px;background:#242627;color:#f2f4f4;font-size:27px;line-height:1;box-shadow:0 4px 14px #0004;cursor:pointer}
body.panel-open #panelBack{display:grid!important;place-items:center!important;visibility:visible!important;pointer-events:auto!important;opacity:1!important;z-index:2147483000!important}
@media(max-width:850px){body.panel-open #panelBack{top:calc(10px + env(safe-area-inset-top,0px))!important;left:10px!important;width:42px!important;height:42px!important}}
@media(max-width:850px){
 body.map-search-active #menuToggle,#menuToggle{display:grid!important;place-items:center!important;position:fixed!important;z-index:5304!important;top:10px!important;left:54px!important;width:40px!important;height:40px!important;border:1px solid #414548!important;border-radius:10px!important;background:#242627!important;color:#f2f4f4!important;font-size:20px!important;box-shadow:0 4px 14px #0004!important}
 #panelBack{top:10px!important;left:10px!important;width:40px!important;height:40px!important}
 body.mobile-menu-open #menuToggle{z-index:5305!important}
 body.mobile-menu-open #panelBack{display:none!important}
 body.mobile-menu-open nav{top:58px!important;z-index:5300!important}
}
@media(min-width:851px){body:not(:has(#mapa.active)) #panelBack{left:66px}}

/* Panel „Co wyjechało?” — zakładki przewoźników i tabela dziennych wyjazdów */
#wyjechalo .departed-carrier-tabs{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:10px;margin:0 0 14px}
#wyjechalo .departed-carrier-tabs button{min-width:0;min-height:64px;border:0;border-radius:0;background:#bd101b;color:#fff;font-size:clamp(16px,4.2vw,24px);font-weight:600;padding:10px 5px}
#wyjechalo .departed-carrier-tabs button.active{background:#a90d17;box-shadow:inset 0 -4px 0 #f1c7c9}
#wyjechalo .departed-table-wrap{width:100%;overflow-x:auto;-webkit-overflow-scrolling:touch}
#wyjechalo .departed-table{width:100%;min-width:360px;border-collapse:collapse;table-layout:fixed;color:var(--text)}
#wyjechalo .departed-table th{background:var(--surface);font-size:clamp(13px,3.4vw,17px);font-weight:800;text-align:center;padding:9px 4px;border-bottom:2px solid var(--border)}
#wyjechalo .departed-table td{padding:8px 4px;text-align:center;border-bottom:2px solid var(--border);font-size:clamp(16px,4vw,21px);font-variant-numeric:tabular-nums}
#wyjechalo .departed-table tbody tr:nth-child(odd){background:color-mix(in srgb,var(--text) 8%,var(--surface))}
#wyjechalo .departed-table tbody tr:nth-child(even){background:color-mix(in srgb,var(--text) 3%,var(--surface))}
#wyjechalo .departed-table .history-fleet{color:#bd302b;font-weight:600}
#wyjechalo .departed-table .departed-vehicle{border:0;background:none;color:inherit;font:inherit;padding:0}
#wyjechalo .departed-table .departed-vehicle:active{opacity:.65}

/* Wspólny bezpieczny układ wszystkich paneli — odstęp od paska i pełne przewijanie. */
@media(max-width:850px){
 html,body{height:100%!important;min-height:100%!important;overflow:hidden!important}
 html body main{
  position:fixed!important;
  top:calc(env(safe-area-inset-top,0px) + 62px)!important;
  right:0!important;bottom:calc(70px + env(safe-area-inset-bottom,0px))!important;left:0!important;
  width:100%!important;height:auto!important;min-height:0!important;
  margin:0!important;padding:0!important;overflow:hidden!important;
 }
 html body main>section:not(#mapa){
  box-sizing:border-box!important;
  width:100%!important;min-width:0!important;max-width:100%!important;
  height:100%!important;min-height:0!important;max-height:100%!important;
  margin:0!important;
  padding:16px 12px 24px!important;
  overflow-x:hidden!important;overflow-y:auto!important;
  -webkit-overflow-scrolling:touch!important;
  overscroll-behavior-y:contain!important;
  touch-action:pan-y!important;
  scroll-padding-top:16px!important;
 }
 html body main>section:not(#mapa).active{display:block!important}
 html body main>section:not(#mapa).active .section-head{
  position:relative!important;top:auto!important;
  margin:0 0 14px!important;padding-top:2px!important;
 }
 html body main>section:not(#mapa).active .surface{margin-bottom:12px}
 html body main>section:not(#mapa).active .table-wrap,
 html body main>section:not(#mapa).active .schedule-browser{
  max-width:100%!important;
 }
 /* Nie zmieniaj pełnoekranowej, nieruchomej mapy. */
 html body main>#mapa{position:fixed!important;inset:0!important;width:100vw!important;height:100dvh!important}
}
@media(min-width:851px){
 html body main>section:not(#mapa).active{
  max-height:calc(100dvh - 78px)!important;
  overflow-x:hidden!important;overflow-y:auto!important;
  -webkit-overflow-scrolling:touch!important;
  overscroll-behavior-y:contain!important;
  padding-bottom:36px!important;
 }
}


/* Poprawka położenia rozwijanego menu na telefonach — uwzględnij wycięcie i pasek statusu. */
@media(max-width:850px){
 html body.mobile-menu-open nav{
  position:fixed!important;
  top:calc(env(safe-area-inset-top,0px) + 58px)!important;
  bottom:calc(82px + env(safe-area-inset-bottom,0px))!important;
  left:8px!important;right:8px!important;
  width:auto!important;height:auto!important;
  min-height:0!important;
  max-height:calc(100dvh - env(safe-area-inset-top,0px) - env(safe-area-inset-bottom,0px) - 154px)!important;
  box-sizing:border-box!important;
  overflow-x:hidden!important;overflow-y:auto!important;
  padding:12px!important;
  z-index:2147482000!important;
  -webkit-overflow-scrolling:touch!important;
 }
 html body.mobile-menu-open nav .nav-brand{
  flex:0 0 auto!important;
  min-height:48px!important;
  padding-top:6px!important;
 }
}


#rozklady .schedule-demand-mark{display:inline-flex;align-items:center;margin-left:6px;padding:2px 5px;border-radius:4px;background:#a72b2b;color:#fff;font-size:10px;font-weight:800;line-height:1.2;vertical-align:middle}

/* VEHICLE ROUTE SCROLL: keep the sheet fixed while the stop list scrolls */
#vehicleDetailContent [data-vehicle-panel="route"]{min-height:0}
#vehicleRouteStops.vehicle-detail-stops{
 max-height:calc(74dvh - 230px)!important;
 overflow-y:auto!important;
 overflow-x:hidden!important;
 overscroll-behavior-y:contain;
 -webkit-overflow-scrolling:touch;
 touch-action:pan-y!important;
 scrollbar-width:thin;
}
#vehicleRouteStops.vehicle-detail-stops .course-stop{touch-action:pan-y!important}


/* Ostateczne wyrównanie nagłówka i kafelków w panelu „Pojazdy na linii”.
   Oba elementy zajmują dokładnie tę samą szerokość wewnątrz sekcji. */
#linia>.section-head,
#linia>.vehicle-lines-surface{
  display:block!important;
  width:100%!important;
  max-width:100%!important;
  min-width:0!important;
  margin-left:0!important;
  margin-right:0!important;
  box-sizing:border-box!important;
}
#linia>.section-head{margin-top:0!important;margin-bottom:14px!important}
#linia>.vehicle-lines-surface{margin-top:0!important}
#linia .vehicle-lines-surface>.toolbar,
#linia .vehicle-lines-surface>#lineResults,
#linia .vehicle-lines-surface .vehicle-line-grid{
  width:100%!important;
  max-width:100%!important;
  box-sizing:border-box!important;
}

/* Znacznik przystanku — proporcje i piktogram dopasowane do wzoru użytkownika. */
.leaflet-marker-icon.stop-marker{width:76px!important;height:80px!important;overflow:visible!important;background:transparent!important;border:0!important;padding:0!important}
.leaflet-marker-icon.stop-marker .stop-icon{position:absolute!important;left:0!important;top:0!important;display:grid!important;place-items:center!important;width:68px!important;height:68px!important;box-sizing:border-box!important;border:3px solid #eafff6!important;border-radius:50%!important;background:#079b70!important;color:#fff!important;box-shadow:0 2px 7px rgba(0,0,0,.58)!important;overflow:visible!important}
.leaflet-marker-icon.stop-marker .stop-sign{display:block!important;width:37px!important;height:37px!important}
.leaflet-marker-icon.stop-marker .stop-pointer{position:absolute!important;left:0!important;top:57px!important;display:block!important;width:22px!important;height:22px!important;z-index:3!important;overflow:visible!important}
.leaflet-tooltip.stop-label{z-index:10000!important;display:block!important;min-width:0!important;margin:0!important;padding:0!important;border:0!important;border-radius:0!important;background:transparent!important;color:#2876d0!important;box-shadow:none!important;text-align:center!important;white-space:nowrap!important;font-size:16px!important;font-weight:800!important;line-height:1.15!important;text-shadow:0 1px 3px #101511,0 0 5px #101511!important}
.leaflet-tooltip.stop-label:before{display:none!important}
.leaflet-tooltip.stop-label .stop-name,.leaflet-tooltip.stop-label .stop-platform{display:block!important;color:#2876d0!important;font-size:16px!important;font-weight:800!important;letter-spacing:0!important}
.leaflet-tooltip.stop-label .stop-platform{margin-top:3px!important;font-size:15px!important}

/* Tablica odjazdów przystanku — układ wzorowany na dostarczonym przykładzie. */
.stop-departures-card{width:min(760px,100%)!important;padding:14px 16px calc(22px + env(safe-area-inset-bottom))!important;background:#111!important;border:1px solid #444!important;border-radius:20px 20px 0 0!important;overflow:hidden!important}
#stopDeparturesContent{flex:1 1 auto;min-height:0;overflow-y:auto;overflow-x:hidden;-webkit-overflow-scrolling:touch;overscroll-behavior:contain}
.stop-board-top{display:flex;align-items:center;gap:12px;min-height:64px;padding:0 2px 12px;border-bottom:1px solid #292929}
.stop-board-name{display:flex;align-items:center;min-width:0;flex:1;border:2px solid #454545;border-radius:12px;overflow:hidden;color:#bbb;font-size:clamp(16px,4.2vw,22px);font-weight:500;white-space:nowrap}
.stop-board-name>b{padding:9px 12px;overflow:hidden;text-overflow:ellipsis}
.stop-board-icon{display:grid;place-items:center;align-self:stretch;flex:none;width:62px;background:#009b70;color:#fff;clip-path:polygon(0 0,100% 0,82% 100%,0 100%)}
.stop-board-icon svg{width:34px;height:34px}
.stop-board-id{flex:none;color:#aaa;font-size:clamp(13px,3.8vw,20px);white-space:nowrap}
.stop-departures-card .stop-card-close{width:34px!important;height:34px!important;flex:none;border-radius:50%!important;font-size:24px!important}
.stop-departures-card .stop-card-tabs{margin:0 -16px 10px!important}
.stop-departures-card .stop-card-tabs button{flex:0 0 25%!important;min-width:120px!important;padding:14px 12px 12px!important;font-size:clamp(15px,4vw,20px)!important;text-align:center!important}
.stop-departures-card .stop-card-panel{padding:2px 2px 12px}
.stop-departures-card .stop-card-panel>.small-note{display:none!important}
.stop-board-item{position:relative;display:grid;grid-template-columns:minmax(0,1fr) auto;gap:8px;min-height:132px;margin:10px 0;padding:16px 12px 12px;border:2px solid #303030;border-radius:18px;background:#111;color:#ddd}
.stop-board-item.is-live{border-color:#bdbdbd}
.stop-board-live-icon{position:absolute;top:7px;left:142px;color:#0aa64a;font-size:26px;font-weight:800;line-height:1;z-index:1}
.stop-board-item:not(.is-live) .stop-board-live-icon{color:#aaa;transform:rotate(-25deg)}
.stop-board-main{min-width:0;display:flex;flex-direction:column;align-items:flex-start}
.stop-board-line{display:inline-flex;align-items:center;gap:8px;max-width:100%;min-height:48px;padding:4px 13px;border-radius:12px;background:#009b70;color:#fff;font-size:clamp(20px,5vw,27px);font-weight:600}
.stop-board-line svg{width:28px;height:28px;flex:none;fill:none;stroke:currentColor;stroke-width:2;stroke-linecap:round;stroke-linejoin:round}
.stop-board-line svg path:first-child{fill:currentColor;stroke:currentColor}
.stop-board-direction{min-width:0;margin:7px 0 9px 3px;color:#bbb;font-size:clamp(17px,4.6vw,23px);line-height:1.2;overflow-wrap:anywhere}
.stop-board-bottom{width:100%;margin-top:auto;padding-top:8px;border-top:2px solid #303030}
.stop-board-access{display:flex;gap:15px;align-items:center;color:#eee;font-size:23px}
.stop-board-right{display:flex;flex-direction:column;align-items:flex-end;justify-content:center;gap:9px;min-width:96px;text-align:right}
.stop-board-countdown{font-size:clamp(25px,6vw,36px);line-height:1;color:#ccc;white-space:nowrap}
.stop-board-clock{display:flex;align-items:center;gap:7px;color:#aaa;font-size:clamp(17px,4.4vw,23px);white-space:nowrap}
.stop-board-clock s{color:#777}
.stop-board-fleet{display:inline-flex;align-items:center;margin-left:6px;padding:3px 7px;border-radius:6px;background:#087e55;color:#fff;font-size:.78em;font-weight:800;line-height:1.2;vertical-align:middle}
.stop-board-actual{display:inline-block;padding:7px 12px;border-radius:22px;background:#079b24;color:#e5f5e8}
.stop-board-time{display:inline-block;padding:7px 12px;border:2px solid #555;border-radius:22px;color:#ccc}
.stop-board-map{display:inline-flex;align-items:center;justify-content:center;gap:9px;min-height:44px;padding:7px 12px;border:2px solid #078d63;border-radius:9px;background:transparent;color:#bbb;font-size:16px;font-weight:700;white-space:nowrap;cursor:pointer}
.stop-board-map svg{width:25px;height:25px;flex:none;fill:none;stroke:currentColor;stroke-width:2;stroke-linecap:round;stroke-linejoin:round}
.stop-board-no-gps{color:#888;font-size:12px}
@media(max-width:520px){.stop-departures-card{width:100%!important}.stop-board-top{gap:7px}.stop-board-icon{width:48px}.stop-board-icon svg{width:29px;height:29px}.stop-board-name>b{padding:8px 7px}.stop-board-item{grid-template-columns:minmax(0,1fr) auto;gap:4px;padding:14px 8px 10px;min-height:120px}.stop-board-live-icon{left:105px;font-size:22px}.stop-board-right{min-width:83px}.stop-board-map{font-size:14px;padding:6px 8px}.stop-board-countdown{font-size:25px}.stop-board-clock{font-size:17px}}

/* Bardziej kompaktowa tablica — więcej odjazdów widocznych jednocześnie. */
.stop-departures-card{padding:10px 12px calc(16px + env(safe-area-inset-bottom))!important}
.stop-board-top{min-height:52px;padding-bottom:8px;gap:8px}
.stop-board-name{font-size:clamp(14px,3.8vw,19px);border-width:1px}
.stop-board-name>b{padding:6px 9px}
.stop-board-icon{width:48px}
.stop-board-icon svg{width:28px;height:28px}
.stop-board-id{font-size:clamp(12px,3.3vw,16px)}
.stop-departures-card .stop-card-tabs{margin:0 -12px 7px!important}
.stop-departures-card .stop-card-tabs button{padding:9px 10px 8px!important;font-size:clamp(13px,3.5vw,17px)!important}
.stop-board-item{min-height:88px;margin:6px 0;padding:9px 9px 7px;border-width:1px;border-radius:12px;gap:5px}
.stop-board-live-icon{top:3px;left:106px;font-size:19px}
.stop-board-main{gap:0}
.stop-board-line{min-height:34px;padding:3px 9px;gap:6px;border-radius:8px;font-size:clamp(16px,4.2vw,21px)}
.stop-board-line svg{width:21px;height:21px}
.stop-board-direction{margin:4px 0 5px 2px;font-size:clamp(14px,3.7vw,18px);line-height:1.15}
.stop-board-bottom{padding-top:4px;border-top-width:1px}
.stop-board-access{gap:10px;font-size:17px}
.stop-board-right{min-width:76px;gap:5px}
.stop-board-countdown{font-size:clamp(20px,5vw,27px)}
.stop-board-clock{gap:4px;font-size:clamp(14px,3.6vw,18px)}
.stop-board-actual,.stop-board-time{padding:4px 8px}
.stop-board-actual{border-radius:16px}
.stop-board-time{border-width:1px}
.stop-board-map{min-height:31px;padding:4px 7px;gap:6px;border-width:1px;border-radius:7px;font-size:12px}
.stop-board-map svg{width:18px;height:18px}
.stop-board-no-gps{font-size:10px}
@media(max-width:520px){
 .stop-departures-card{padding:9px 10px calc(14px + env(safe-area-inset-bottom))!important}
 .stop-departures-card .stop-card-tabs{margin:0 -10px 6px!important}
 .stop-board-top{gap:6px}
 .stop-board-icon{width:42px}
 .stop-board-icon svg{width:25px;height:25px}
 .stop-board-name>b{padding:6px}
 .stop-board-item{min-height:82px;padding:8px 7px 6px;gap:3px}
 .stop-board-live-icon{left:91px;font-size:17px}
 .stop-board-right{min-width:69px;gap:4px}
 .stop-board-countdown{font-size:20px}
 .stop-board-clock{font-size:14px}
 .stop-board-map{font-size:11px;padding:3px 5px}
}

/* Końcowa poprawka przewijania: każda zakładka ma pełny, niezależny scroll
   i dodatkowy zapas na dole, aby ostatni rekord nie chował się pod nawigacją. */
@media(max-width:850px){
 html body main>section:not(#mapa).active{
  display:block!important;
  height:100%!important;
  min-height:0!important;
  max-height:100%!important;
  overflow-x:hidden!important;
  overflow-y:auto!important;
  -webkit-overflow-scrolling:touch!important;
  overscroll-behavior-y:contain!important;
  touch-action:pan-y!important;
  padding-bottom:calc(132px + env(safe-area-inset-bottom,0px))!important;
  scroll-padding-bottom:calc(132px + env(safe-area-inset-bottom,0px))!important;
 }
 html body main>section:not(#mapa).active .surface,
 html body main>section:not(#mapa).active .schedule-browser,
 html body main>section:not(#mapa).active #selectedLineSchedule{
  min-height:0!important;
  overflow:visible!important;
 }
 #rozklady.active{
  bottom:calc(66px + env(safe-area-inset-bottom,0px))!important;
  padding-bottom:calc(132px + env(safe-area-inset-bottom,0px))!important;
  -webkit-overflow-scrolling:touch!important;
 }
 #rozklady .schedule-stop-list{padding-bottom:28px!important}
}
@media(min-width:851px){
 html body main>section:not(#mapa).active{
  overflow-x:hidden!important;overflow-y:auto!important;
  -webkit-overflow-scrolling:touch!important;
  padding-bottom:52px!important;
 }
}
#rozklady .schedule-stop-label{
 display:block!important;
 min-width:0;
 padding:2px 0;
 text-align:left;
 overflow-wrap:anywhere;
 line-height:1.4;
}


.city-switch{display:flex;align-items:center;gap:7px;flex-shrink:0;padding:5px 9px;border:1px solid var(--border,#29483b);border-radius:12px;background:var(--panel,#10251d);color:var(--text,#f2f7f3);font-size:12px;font-weight:700}
.city-switch select{max-width:118px;border:0;outline:0;background:transparent;color:inherit;font:inherit;font-size:13px;font-weight:800}
.city-switch select option{color:#17251e;background:#fff}
@media(max-width:600px){header{gap:7px!important}.city-switch{padding:5px 7px;gap:4px}.city-switch label{display:none}.city-switch select{max-width:92px;font-size:12px}.brand .subtitle{font-size:10px}}

/* Wybór miasta obok stałego logo na górnym pasku */
#mapTopBar{justify-content:flex-start!important;gap:12px!important}
#mapTopBar .topbar-city-picker{
 margin-left:0!important;max-width:170px!important;width:auto!important;
 min-width:118px!important;padding:8px 30px 8px 11px!important;
 border:1px solid #53615b!important;border-radius:10px!important;
 background:#303735!important;color:#f4f6f5!important;
 font:750 14px/1.2 Inter,-apple-system,BlinkMacSystemFont,"Segoe UI",Arial,sans-serif!important;
 outline:none!important;cursor:pointer!important;
}
#mapTopBar .topbar-city-picker option{background:#242b28!important;color:#f4f6f5!important}
:root[data-theme="light"] #mapTopBar .topbar-city-picker{background:#303735!important;color:#f4f6f5!important;border-color:#53615b!important}
:root[data-theme="christmas"] #mapTopBar .topbar-city-picker{background:#174a34!important;color:#effff2!important;border-color:#4b8062!important}
@media(max-width:520px){#mapTopBar .topbar-city-picker{min-width:108px!important;max-width:138px!important;font-size:13px!important;padding:8px 25px 8px 9px!important}}


/* Naprawa klikalności: pasek wcześniej miał pointer-events:none. */
#mapTopBar{pointer-events:auto!important}
#mapTopBar .topbar-city-picker{
 position:relative!important;z-index:2147483002!important;
 pointer-events:auto!important;touch-action:manipulation!important;
 cursor:pointer!important;appearance:auto!important;-webkit-appearance:menulist!important;
}
#mapTopBar .map-brand-logo{pointer-events:none!important}


/* Stabilna karta pojazdu: nagłówek i zakładki zostają na miejscu,
   a cała sekcja TRASA (linia, kierunek i lista przystanków) przewija się razem. */
#vehicleDetailContent{
 display:flex!important;flex-direction:column!important;
 height:100%!important;min-height:0!important;overflow:hidden!important;
 touch-action:pan-y!important;
}
#vehicleDetailContent>.vehicle-detail-head,
#vehicleDetailContent>.vehicle-detail-meta,
#vehicleDetailContent>.vehicle-detail-tabs{flex:0 0 auto!important}
#vehicleDetailContent>.vehicle-tab-panel{display:none!important}
#vehicleDetailContent>.vehicle-tab-panel.active{
 display:block!important;flex:1 1 0%!important;min-height:0!important;
 overflow-y:auto!important;overflow-x:hidden!important;
 -webkit-overflow-scrolling:touch!important;overscroll-behavior-y:contain!important;
 touch-action:pan-y!important;
}
#vehicleDetailContent>.vehicle-tab-panel.active[data-vehicle-panel="route"]{
 padding-bottom:calc(18px + env(safe-area-inset-bottom))!important;
}
#vehicleRouteStops{overflow:visible!important;max-height:none!important}
.vehicle-detail-stops .course-live-bus{
 display:grid!important;visibility:visible!important;opacity:1!important;
 width:20px!important;height:20px!important;z-index:8!important;
}
.vehicle-detail-stops .course-live-bus svg{
 display:block!important;width:16px!important;height:16px!important;
 fill:#fff!important;visibility:visible!important;opacity:1!important;
}
\n/* Nowe znaczniki przystanków: wariant 4 z ikoną przodu autobusu. */\n#map .leaflet-marker-icon.stop-marker{width:36px!important;height:36px!important;margin-left:-18px!important;margin-top:-18px!important;background:transparent!important;border:0!important;padding:0!important;overflow:visible!important}\n#map .leaflet-marker-icon.stop-marker .stop-icon{position:relative!important;inset:auto!important;display:grid!important;place-items:center!important;width:32px!important;height:32px!important;min-width:32px!important;min-height:32px!important;box-sizing:border-box!important;border:2px solid #079b70!important;border-radius:50%!important;background:transparent!important;color:#079b70!important;box-shadow:none!important;padding:0!important}\n#map .leaflet-marker-icon.stop-marker .stop-icon .stop-sign{display:block!important;width:19px!important;height:19px!important;max-width:none!important;max-height:none!important}\n#map .leaflet-marker-icon.stop-marker .stop-pointer{display:none!important}\n
/* Galeria zdjęć pojazdów Transportie */
.gallery-upload-form{display:grid;gap:8px;margin:18px 0;padding:14px;border:1px solid var(--line);border-radius:12px;background:var(--surface)}
.gallery-upload-form h3,.admin-gallery-section h3{margin:0 0 5px;font-size:16px}
.gallery-upload-form input,.gallery-upload-form select{width:100%;min-width:0;margin:0 0 5px}
.gallery-upload-form input[type=file]{padding:9px;font-size:12px}
.gallery-upload-form button{width:100%;margin-top:5px}
.admin-gallery-section{margin-top:26px;padding-top:18px;border-top:1px solid var(--line)}
.admin-gallery-card{display:grid;grid-template-columns:minmax(120px,220px) minmax(0,1fr);gap:14px;padding:14px 0;border-bottom:1px solid var(--line)}
.admin-gallery-card>img{width:100%;aspect-ratio:4/3;object-fit:cover;border-radius:9px;background:#222}
.admin-gallery-info{display:flex;flex-direction:column;gap:7px;min-width:0}
.admin-gallery-info small,.vehicle-gallery-photo small{color:var(--muted);font-size:11px;overflow-wrap:anywhere}
.admin-gallery-info p{margin:0;font-size:13px}
.admin-gallery-actions{display:flex;gap:8px;flex-wrap:wrap;margin-top:auto}
.admin-gallery-actions button{min-width:90px}
.vehicle-gallery-grid{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:10px;padding:3px 0 18px}
.vehicle-gallery-photo{min-width:0;margin:0;padding:7px;border:1px solid #303030;border-radius:8px;background:#191919}
.vehicle-gallery-photo a{display:block}
.vehicle-gallery-photo img{display:block;width:100%;aspect-ratio:4/3;object-fit:cover;border-radius:5px;background:#242424}
.vehicle-gallery-photo figcaption{margin-top:7px;color:#eee;font-size:12px;overflow-wrap:anywhere}
.vehicle-gallery-photo small{display:block;margin-top:5px}
.vehicle-detail-tabs{grid-template-columns:repeat(4,minmax(0,1fr))!important}
.vehicle-detail-tabs button{font-size:clamp(9px,2.2vw,13px)!important}
@media(max-width:520px){.admin-gallery-card{grid-template-columns:1fr}.admin-gallery-card>img{max-width:100%;max-height:240px}.vehicle-gallery-grid{gap:7px}.vehicle-gallery-photo{padding:5px}}

/* Rozkład brygadowy — układ wzorowany na zaakceptowanym ekranie */
.vehicle-tab-panel[data-vehicle-panel="brigade"]{background:#f5f5f5!important;color:#222!important;padding:12px 16px 28px!important;overflow-y:auto!important;overscroll-behavior:contain}
.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-detail-section{background:transparent!important;border:0!important;padding:0!important;margin:0!important}
.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-detail-section>h3{display:none!important}
.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-brigade-note{color:#555!important;background:transparent!important;border:0!important;padding:4px 0 12px!important}
.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-courses{display:flex!important;flex-direction:column!important;gap:14px!important;padding:4px 0 20px!important}
.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-course{background:#f7f7f7!important;border:3px solid #12b52c!important;border-radius:0!important;padding:22px 18px!important;color:#222!important}
.vehicle-duty-course-heading{display:flex;justify-content:space-between;align-items:center;gap:10px;margin:0 0 20px;font-size:19px;font-weight:700;color:#222}
.vehicle-duty-course-heading small{font-size:14px;color:#666;font-weight:500;white-space:nowrap}
.vehicle-duty-course.is-current .vehicle-duty-course-heading{justify-content:center;text-align:center;font-size:20px}
.vehicle-duty-timeline{position:relative;display:flex;flex-direction:column;gap:0;padding:0 0 0 0}
.vehicle-duty-timeline-stop{display:grid;grid-template-columns:94px 34px minmax(0,1fr);align-items:start;gap:8px;position:relative;min-height:84px;color:#222}
.vehicle-duty-timeline-stop time{font-size:17px;color:#666;text-align:center;padding-top:5px;font-variant-numeric:tabular-nums}
.vehicle-duty-pin{position:relative;z-index:1;justify-self:center;width:16px;height:16px;margin-top:8px;border-radius:50%;background:#087df0}
.vehicle-duty-timeline-stop:not(:last-child) .vehicle-duty-pin:after{content:"";position:absolute;z-index:-1;top:16px;left:7px;width:4px;height:calc(100% + 70px);min-height:60px;background:#087df0}
.vehicle-duty-stop-info{font-size:17px;line-height:1.35;padding:0 0 20px}
.vehicle-duty-stop-info strong{font-weight:500}
.vehicle-duty-stop-info small{display:block;color:#666;font-size:13px;margin-top:5px}
.vehicle-duty-timeline-stop.is-collapsed:not(:first-child):not(:last-child){display:none}
.vehicle-duty-expand{display:flex;align-items:center;gap:10px;margin:0 auto 2px;border:0;background:transparent;color:#19a83a;font-size:16px;font-weight:700;padding:8px 12px;cursor:pointer}
.vehicle-duty-expand span{font-size:23px;line-height:1}
.vehicle-duty-break{display:grid;grid-template-columns:94px 34px minmax(0,1fr);align-items:center;gap:8px;padding:20px 0;border-top:1px solid #ddd;border-bottom:1px solid #ddd;color:#222}
.vehicle-duty-break span{font-size:16px;color:#666;text-align:center}
.vehicle-duty-break i{width:13px;height:13px;border-radius:50%;background:#bbb;justify-self:center}
.vehicle-duty-break strong{font-size:17px;font-weight:500}
.vehicle-duty-source{font-size:12px;color:#777;padding:0 0 10px}
.vehicle-duty-current-note{font-size:12px;color:#777;padding-bottom:8px}
:root[data-theme="dark"] .vehicle-tab-panel[data-vehicle-panel="brigade"]{background:#f5f5f5!important;color:#222!important}
@media(max-width:520px){.vehicle-tab-panel[data-vehicle-panel="brigade"]{padding:10px 16px 26px!important}.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-course{padding:20px 14px!important}.vehicle-duty-timeline-stop{grid-template-columns:82px 30px minmax(0,1fr);min-height:76px}.vehicle-duty-break{grid-template-columns:82px 30px minmax(0,1fr)}.vehicle-duty-stop-info{font-size:16px}.vehicle-duty-course-heading{font-size:18px}.vehicle-duty-course-heading small{font-size:12px}}

/* Korekta rozkładu brygadowego — aktywny kurs w ramce, pozostałe jako lista */
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"]{background:#f5f5f5!important;color:#222!important;padding:12px 16px calc(28px + env(safe-area-inset-bottom))!important;overflow-y:auto!important;overflow-x:hidden!important;-webkit-overflow-scrolling:touch!important;overscroll-behavior-y:contain!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-detail-section{background:transparent!important;border:0!important;padding:0!important;margin:0!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-detail-section>h3,#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-brigade-note,#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-source{display:none!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-courses{--duty-time-col:94px;--duty-pin-col:34px;--duty-gap:8px;display:flex!important;flex-direction:column!important;gap:0!important;width:100%!important;padding:4px 0 24px!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-course{display:block!important;width:100%!important;box-sizing:border-box!important;border:0!important;border-radius:0!important;background:transparent!important;color:#222!important;padding:18px 8px!important;margin:0!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-course.is-current{border:3px solid #12b52c!important;border-radius:0!important;background:#f7f7f7!important;padding:20px 14px!important;margin:0 0 16px!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-course-heading{display:none!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-course.is-current .vehicle-duty-course-heading{display:flex!important;justify-content:center!important;align-items:center!important;margin:0 0 24px!important;padding:0!important;border:0!important;color:#222!important;font-size:20px!important;font-weight:600!important;text-align:center!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-course.is-current .vehicle-duty-course-heading small{display:none!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-timeline{display:flex!important;flex-direction:column!important;gap:0!important;position:relative!important;width:100%!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-timeline-stop{display:grid!important;grid-template-columns:var(--duty-time-col) var(--duty-pin-col) minmax(0,1fr)!important;column-gap:var(--duty-gap)!important;align-items:start!important;position:relative!important;min-height:84px!important;color:#222!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-timeline-stop time{display:block!important;padding:4px 0 0!important;text-align:center!important;color:#666!important;font-size:17px!important;font-weight:400!important;font-variant-numeric:tabular-nums!important;white-space:nowrap!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-pin{display:block!important;position:relative!important;z-index:2!important;justify-self:center!important;width:17px!important;height:17px!important;margin:8px 0 0!important;border-radius:50% 50% 50% 0!important;transform:rotate(-45deg)!important;background:#087df0!important;box-shadow:none!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-pin:before{content:""!important;position:absolute!important;left:5px!important;top:5px!important;width:7px!important;height:7px!important;border-radius:50%!important;background:#fff!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-timeline-stop:not(:last-child):after{content:""!important;position:absolute!important;z-index:1!important;left:calc(var(--duty-time-col) + var(--duty-gap) + var(--duty-pin-col)/2)!important;top:25px!important;bottom:-8px!important;width:4px!important;transform:translateX(-50%)!important;background:#087df0!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-stop-info{display:block!important;min-width:0!important;padding:0 0 20px!important;color:#222!important;font-size:17px!important;line-height:1.4!important;overflow-wrap:anywhere!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-stop-info strong{color:#222!important;font-size:inherit!important;font-weight:400!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-stop-info small{display:block!important;margin-top:5px!important;color:#666!important;font-size:13px!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-expand{display:flex!important;justify-content:center!important;align-items:center!important;gap:10px!important;margin:0 auto 2px!important;padding:8px 12px!important;border:0!important;background:transparent!important;color:#19a83a!important;font-size:16px!important;font-weight:600!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-break{display:grid!important;grid-template-columns:var(--duty-time-col) var(--duty-pin-col) minmax(0,1fr)!important;column-gap:var(--duty-gap)!important;align-items:center!important;padding:20px 0!important;margin:0!important;border-top:1px solid #d8d8d8!important;border-bottom:1px solid #d8d8d8!important;color:#222!important;background:transparent!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-break span{color:#666!important;font-size:17px!important;text-align:center!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-break i{display:block!important;width:13px!important;height:13px!important;border-radius:50%!important;background:#bbb!important;justify-self:center!important;box-shadow:0 2px 4px #0002!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-break strong{color:#222!important;font-size:17px!important;font-weight:400!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-current-note{color:#777!important;font-size:12px!important}
@media(max-width:520px){#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"]{padding:10px 16px calc(26px + env(safe-area-inset-bottom))!important}#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-courses{--duty-time-col:82px;--duty-pin-col:30px;--duty-gap:8px}#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-course.is-current{padding:20px 12px!important}#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-timeline-stop{min-height:78px!important}#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-stop-info{font-size:16px!important;padding-bottom:18px!important}#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-break{padding:18px 0!important}}
:root[data-theme="dark"] #vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"]{background:#f5f5f5!important;color:#222!important}

/* Czynaczas: czarne tło całej karty i pełna szerokość trzech zakładek */
#vehicleDetailContent,#vehicleDetailContent .vehicle-tab-panel,#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"]{background:#101112!important;color:#f1f3f3!important}
#vehicleDetailContent .vehicle-detail-tabs{display:grid!important;grid-template-columns:repeat(3,minmax(0,1fr))!important;width:100%!important;min-width:100%!important;max-width:none!important;box-sizing:border-box!important;gap:0!important;margin:0 0 8px!important;padding:0!important;border-bottom:1px solid #343839!important;background:#101112!important}
#vehicleDetailContent .vehicle-detail-tabs button{display:flex!important;align-items:center!important;justify-content:center!important;width:100%!important;min-width:0!important;max-width:none!important;flex:initial!important;box-sizing:border-box!important;padding:14px 3px 11px!important;margin:0!important;border:0!important;border-bottom:3px solid transparent!important;background:transparent!important;color:#aeb5b5!important;font-size:clamp(10px,2.9vw,15px)!important;line-height:1.15!important;font-weight:750!important;letter-spacing:0!important;white-space:nowrap!important;text-align:center!important}
#vehicleDetailContent .vehicle-detail-tabs button.active{color:#00b765!important;border-bottom-color:#00ad5b!important}
#vehicleDetailContent .vehicle-tab-panel{display:none;background:#101112!important;color:#f1f3f3!important;padding:0 16px 14px!important}
#vehicleDetailContent .vehicle-tab-panel.active{display:block!important}
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"]{background:#101112!important;color:#f1f3f3!important;padding:12px 16px calc(28px + env(safe-area-inset-bottom))!important;overflow-y:auto!important;overflow-x:hidden!important;-webkit-overflow-scrolling:touch!important;overscroll-behavior-y:contain!important}
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-course{background:transparent!important;border:0!important;color:#f1f3f3!important}
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-course.is-current{background:#111!important;border:3px solid #12b52c!important;color:#f1f3f3!important}
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-course-heading,#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-stop-info,#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-stop-info strong,#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-break strong{color:#f1f3f3!important}
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-timeline-stop time,#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-break span{color:#aeb5b5!important}
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-stop-info small,#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-course-heading small{color:#aeb5b5!important}
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-break{border-color:#343839!important;background:transparent!important}
@media(max-width:520px){#vehicleDetailContent .vehicle-detail-tabs button{padding:13px 2px 10px!important;font-size:clamp(10px,3vw,13px)!important}#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"]{padding-left:14px!important;padding-right:14px!important}}

/* Finalne odwzorowanie rozkładu brygadowego — ciemna karta, czytelna oś czasu */
body.vehicle-detail-open #vehicleDetailContent,
body.vehicle-detail-open #vehicleDetailContent .vehicle-tab-panel,
body.vehicle-detail-open #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"],
body.vehicle-detail-open #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-detail-section,
body.vehicle-detail-open #vehicleDetailContent #vehicleBrigadeCourses{
 background:#101112!important;color:#f2f4f4!important;
}
body.vehicle-detail-open #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"]{
 display:none;padding:12px 16px calc(28px + env(safe-area-inset-bottom))!important;
 overflow-y:auto!important;overflow-x:hidden!important;
 -webkit-overflow-scrolling:touch!important;overscroll-behavior-y:contain!important;
}
body.vehicle-detail-open #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"].active{display:block!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-detail-section{border:0!important;padding:0!important;margin:0!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-detail-section>h3,
body.vehicle-detail-open #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-brigade-note,
body.vehicle-detail-open #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-source{display:none!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-courses{display:flex!important;flex-direction:column!important;gap:0!important;width:100%!important;padding:4px 0 24px!important;background:#101112!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-course{display:block!important;width:100%!important;box-sizing:border-box!important;margin:0!important;padding:18px 8px!important;border:0!important;border-radius:0!important;background:#101112!important;color:#f2f4f4!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-course.is-current{margin:0 0 16px!important;padding:22px 14px!important;border:3px solid #10b94e!important;border-radius:0!important;background:#111!important;box-shadow:none!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-course-heading{display:none!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-course.is-current .vehicle-duty-course-heading{display:flex!important;justify-content:center!important;align-items:center!important;margin:0 0 24px!important;padding:0!important;border:0!important;color:#f5f5f5!important;font-size:20px!important;font-weight:600!important;text-align:center!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-course.is-current .vehicle-duty-course-heading small{display:none!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-timeline{position:relative!important;display:flex!important;flex-direction:column!important;gap:0!important;width:100%!important;background:transparent!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-timeline-stop{position:relative!important;display:grid!important;grid-template-columns:94px 34px minmax(0,1fr)!important;column-gap:8px!important;align-items:start!important;min-height:84px!important;color:#f2f4f4!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-timeline-stop time{display:block!important;padding:4px 0 0!important;text-align:center!important;color:#aeb5b5!important;font-size:17px!important;font-weight:400!important;font-variant-numeric:tabular-nums!important;white-space:nowrap!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-pin{display:block!important;position:relative!important;z-index:2!important;justify-self:center!important;width:18px!important;height:18px!important;margin:7px 0 0!important;border-radius:50% 50% 50% 0!important;transform:rotate(-45deg)!important;background:#087df0!important;box-shadow:none!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-pin:before{content:""!important;position:absolute!important;left:5px!important;top:5px!important;width:8px!important;height:8px!important;border-radius:50%!important;background:#fff!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-pin:after{content:none!important;display:none!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-timeline-stop:not(:last-child):after{content:""!important;display:block!important;position:absolute!important;z-index:1!important;left:calc(94px + 8px + 17px)!important;top:25px!important;bottom:-7px!important;width:4px!important;transform:translateX(-50%)!important;background:#087df0!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-stop-info{display:block!important;min-width:0!important;padding:0 0 20px!important;color:#f2f4f4!important;font-size:17px!important;line-height:1.4!important;overflow-wrap:anywhere!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-stop-info strong{color:#f2f4f4!important;font-size:inherit!important;font-weight:400!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-stop-info small{display:block!important;margin-top:5px!important;color:#aeb5b5!important;font-size:13px!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-course-meta{margin:4px 0 0 calc(94px + 8px + 34px + 8px);color:#aeb5b5!important;font-size:14px!important;line-height:1.5!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-expand{display:flex!important;justify-content:center!important;align-items:center!important;gap:10px!important;margin:0 auto 2px!important;padding:8px 12px!important;border:0!important;background:transparent!important;color:#10bd58!important;font-size:16px!important;font-weight:700!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-expand span{font-size:23px!important;line-height:1!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-break{display:grid!important;grid-template-columns:94px 34px minmax(0,1fr)!important;column-gap:8px!important;align-items:center!important;margin:0!important;padding:20px 0!important;border-top:1px solid #343839!important;border-bottom:1px solid #343839!important;background:#101112!important;color:#f2f4f4!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-break span{color:#aeb5b5!important;font-size:17px!important;text-align:center!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-break i{display:block!important;width:13px!important;height:13px!important;border-radius:50%!important;background:#aaa!important;justify-self:center!important;box-shadow:0 2px 4px #0005!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-break strong{color:#f2f4f4!important;font-size:17px!important;font-weight:400!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-current-note{color:#aeb5b5!important;font-size:12px!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-detail-tabs{display:grid!important;grid-template-columns:repeat(3,minmax(0,1fr))!important;width:100%!important;max-width:none!important;box-sizing:border-box!important;gap:0!important;background:#101112!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-detail-tabs button{display:flex!important;align-items:center!important;justify-content:center!important;width:100%!important;min-width:0!important;max-width:none!important;flex:initial!important;box-sizing:border-box!important;padding:14px 3px 11px!important;white-space:normal!important;text-align:center!important;font-size:clamp(11px,3vw,15px)!important;line-height:1.15!important}
@media(max-width:520px){
 body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-courses{--duty-time-col:82px}
 body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-timeline-stop{grid-template-columns:82px 30px minmax(0,1fr)!important;min-height:78px!important}
 body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-timeline-stop:not(:last-child):after{left:calc(82px + 8px + 15px)!important}
 body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-course-meta{margin-left:calc(82px + 8px + 30px + 8px)}
 body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-stop-info{font-size:16px!important;padding-bottom:18px!important}
 body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-break{grid-template-columns:82px 30px minmax(0,1fr)!important;padding:18px 0!important}
 body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-course.is-current{padding:20px 12px!important}
 body.vehicle-detail-open #vehicleDetailContent .vehicle-detail-tabs button{padding:13px 2px 10px!important;font-size:clamp(10px,2.9vw,13px)!important}
}

/* Twarda poprawka: żadna warstwa rozkładu brygadowego nie może być biała */
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"],
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"].active,
#vehicleDetailContent #vehicleBrigadeCourses,
#vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course,
#vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-break{background-color:#101112!important;color:#f2f4f4!important}
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] *,
#vehicleDetailContent #vehicleBrigadeCourses *{color:inherit}
#vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course.is-current{background-color:#111!important;border:3px solid #10b94e!important}
#vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline-stop time,
#vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-break span,
#vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-stop-info small,
#vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course-meta{color:#aeb5b5!important}
#vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-expand{color:#10bd58!important}

/* FINAL: wierne odwzorowanie panelu rozkładu brygadowego Czynaczas (ciemna wersja Transportie) */
#vehicleDetailOverlay.open .vehicle-detail-card,
#vehicleDetailOverlay.open #vehicleDetailContent,
#vehicleDetailOverlay.open #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"],
#vehicleDetailOverlay.open #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-detail-section,
#vehicleDetailOverlay.open #vehicleDetailContent #vehicleBrigadeCourses,
#vehicleDetailOverlay.open #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course,
#vehicleDetailOverlay.open #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline,
#vehicleDetailOverlay.open #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-break{
 background:#101112!important;
 background-color:#101112!important;
 color:#f1f3f3!important;
}
#vehicleDetailOverlay.open .vehicle-detail-card{padding:9px 0 calc(16px + env(safe-area-inset-bottom))!important;animation:vehicleSheetSmoothIn .34s cubic-bezier(.22,.8,.25,1) both!important;will-change:transform,opacity}
@keyframes vehicleSheetSmoothIn{from{transform:translate3d(0,28px,0);opacity:.72}to{transform:translate3d(0,0,0);opacity:1}}
#vehicleDetailOverlay .vehicle-detail-backdrop{transition:opacity .28s ease}
#vehicleDetailOverlay:not(.open) .vehicle-detail-backdrop{opacity:0}
#vehicleDetailOverlay.open .vehicle-detail-backdrop{opacity:1}
#vehicleDetailOverlay.open #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"]{
 display:none!important;
 min-height:100%!important;
 padding:12px 16px calc(28px + env(safe-area-inset-bottom))!important;
 overflow-x:hidden!important;
}
#vehicleDetailOverlay.open #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"].active{display:block!important}
#vehicleDetailOverlay.open #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-detail-section{margin:0!important;padding:0!important;border:0!important}
#vehicleDetailOverlay.open #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-detail-section>h3,
#vehicleDetailOverlay.open #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-brigade-note,
#vehicleDetailOverlay.open #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-source,
#vehicleDetailOverlay.open #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-current-note{display:none!important}
#vehicleDetailOverlay.open #vehicleDetailContent .vehicle-detail-tabs{
 display:grid!important;grid-template-columns:repeat(3,minmax(0,1fr))!important;
 width:100%!important;max-width:none!important;min-width:100%!important;
 gap:0!important;margin:0 0 8px!important;padding:0!important;
 background:#101112!important;border-bottom:1px solid #343839!important;
}
#vehicleDetailOverlay.open #vehicleDetailContent .vehicle-detail-tabs button{
 display:flex!important;align-items:center!important;justify-content:center!important;
 flex:initial!important;width:100%!important;max-width:none!important;min-width:0!important;
 box-sizing:border-box!important;margin:0!important;padding:14px 3px 11px!important;
 border:0!important;border-bottom:3px solid transparent!important;
 background:#101112!important;color:#aeb5b5!important;
 font-size:clamp(10px,2.9vw,15px)!important;line-height:1.15!important;
 font-weight:750!important;white-space:nowrap!important;text-align:center!important;
}
#vehicleDetailOverlay.open #vehicleDetailContent .vehicle-detail-tabs button.active{color:#00b765!important;border-bottom-color:#00b765!important}
#vehicleDetailOverlay.open #vehicleDetailContent #vehicleBrigadeCourses{
 --duty-time-col:94px;--duty-pin-col:34px;--duty-gap:8px;
 display:flex!important;flex-direction:column!important;gap:0!important;
 width:100%!important;box-sizing:border-box!important;padding:4px 0 24px!important;
}
#vehicleDetailOverlay.open #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course{
 display:block!important;width:100%!important;box-sizing:border-box!important;
 margin:0!important;padding:18px 8px!important;border:0!important;border-radius:0!important;
 background:#101112!important;color:#f1f3f3!important;
}
#vehicleDetailOverlay.open #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course.is-current{
 margin:0 0 16px!important;padding:22px 14px!important;
 border:3px solid #10b94e!important;border-radius:0!important;
 background:#101112!important;box-shadow:none!important;
}
#vehicleDetailOverlay.open #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course-heading{display:none!important}
#vehicleDetailOverlay.open #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course.is-current .vehicle-duty-course-heading{
 display:flex!important;justify-content:center!important;align-items:center!important;
 margin:0 0 24px!important;padding:0!important;border:0!important;
 background:transparent!important;color:#f1f3f3!important;
 font-size:20px!important;font-weight:600!important;text-align:center!important;
}
#vehicleDetailOverlay.open #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course.is-current .vehicle-duty-course-heading small{display:none!important}
#vehicleDetailOverlay.open #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline{
 display:flex!important;flex-direction:column!important;gap:0!important;
 position:relative!important;width:100%!important;background:transparent!important;
}
#vehicleDetailOverlay.open #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline-stop{
 display:grid!important;grid-template-columns:var(--duty-time-col) var(--duty-pin-col) minmax(0,1fr)!important;
 column-gap:var(--duty-gap)!important;align-items:start!important;
 position:relative!important;min-height:84px!important;background:transparent!important;
 color:#f1f3f3!important;
}
#vehicleDetailOverlay.open #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline-stop time{
 display:block!important;padding:4px 0 0!important;text-align:center!important;
 color:#aeb5b5!important;font-size:17px!important;font-weight:400!important;
 font-variant-numeric:tabular-nums!important;white-space:nowrap!important;
}
#vehicleDetailOverlay.open #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-pin{
 display:block!important;position:relative!important;z-index:2!important;
 justify-self:center!important;width:18px!important;height:18px!important;
 margin:7px 0 0!important;border-radius:50% 50% 50% 0!important;
 transform:rotate(-45deg)!important;background:#087df0!important;box-shadow:none!important;
}
#vehicleDetailOverlay.open #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-pin:before{
 content:""!important;position:absolute!important;left:5px!important;top:5px!important;
 width:8px!important;height:8px!important;border-radius:50%!important;background:#fff!important;
}
#vehicleDetailOverlay.open #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline-stop:not(.is-last):after{
 content:""!important;display:block!important;position:absolute!important;z-index:1!important;
 left:calc(var(--duty-time-col) + var(--duty-gap) + var(--duty-pin-col)/2)!important;
 top:25px!important;bottom:-7px!important;width:4px!important;
 transform:translateX(-50%)!important;background:#087df0!important;
}
#vehicleDetailOverlay.open #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-stop-info{
 display:block!important;min-width:0!important;padding:0 0 20px!important;
 color:#f1f3f3!important;font-size:17px!important;line-height:1.4!important;
 overflow-wrap:anywhere!important;
}
#vehicleDetailOverlay.open #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-stop-info strong{
 color:#f1f3f3!important;font-size:inherit!important;font-weight:400!important;
}
#vehicleDetailOverlay.open #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-stop-info small{
 display:block!important;margin-top:5px!important;color:#aeb5b5!important;font-size:13px!important;
}
#vehicleDetailOverlay.open #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course-meta{
 margin:4px 0 0 calc(var(--duty-time-col) + var(--duty-gap) + var(--duty-pin-col) + var(--duty-gap))!important;
 color:#aeb5b5!important;font-size:14px!important;line-height:1.5!important;
}
#vehicleDetailOverlay.open #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-expand{
 display:flex!important;justify-content:center!important;align-items:center!important;gap:10px!important;
 margin:0 auto 2px!important;padding:8px 12px!important;border:0!important;
 background:transparent!important;color:#10bd58!important;font-size:16px!important;font-weight:700!important;
}
#vehicleDetailOverlay.open #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-expand span{font-size:23px!important;line-height:1!important}
#vehicleDetailOverlay.open #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-break{
 display:grid!important;grid-template-columns:var(--duty-time-col) var(--duty-pin-col) minmax(0,1fr)!important;
 column-gap:var(--duty-gap)!important;align-items:center!important;
 margin:0!important;padding:20px 0!important;
 border-top:1px solid #343839!important;border-bottom:1px solid #343839!important;
 background:#101112!important;color:#f1f3f3!important;
}
#vehicleDetailOverlay.open #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-break span{
 color:#aeb5b5!important;font-size:17px!important;text-align:center!important;
}
#vehicleDetailOverlay.open #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-break i{
 display:block!important;width:13px!important;height:13px!important;border-radius:50%!important;
 background:#aaa!important;justify-self:center!important;box-shadow:0 2px 4px #0005!important;
}
#vehicleDetailOverlay.open #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-break strong{
 color:#f1f3f3!important;font-size:17px!important;font-weight:400!important;
}
@media(max-width:520px){
 #vehicleDetailOverlay.open #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"]{padding:10px 16px calc(26px + env(safe-area-inset-bottom))!important}
 #vehicleDetailOverlay.open #vehicleDetailContent #vehicleBrigadeCourses{--duty-time-col:82px;--duty-pin-col:30px;--duty-gap:8px}
 #vehicleDetailOverlay.open #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline-stop{min-height:78px!important}
 #vehicleDetailOverlay.open #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-stop-info{font-size:16px!important;padding-bottom:18px!important}
 #vehicleDetailOverlay.open #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course.is-current{padding:20px 12px!important}
 #vehicleDetailOverlay.open #vehicleDetailContent .vehicle-detail-tabs button{padding:13px 2px 10px!important;font-size:clamp(10px,2.9vw,13px)!important}
}

/* Karta kursu brygadowego: godziny, czas, dystans, rozwijanie i mapa */
#vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course-meta{display:block!important;margin:5px 0 0 calc(var(--duty-time-col,82px) + var(--duty-gap,8px) + var(--duty-pin-col,30px) + var(--duty-gap,8px))!important;color:#aeb5b5!important;font-size:14px!important;line-height:1.45!important}
#vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-expand,
#vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-map-button{display:flex!important;justify-content:center!important;align-items:center!important;min-height:42px!important;margin:10px auto 0!important;padding:8px 18px!important;border-radius:6px!important;font-size:15px!important;font-weight:650!important}
#vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-expand{color:#18bd63!important;background:transparent!important;border:0!important}
#vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-map-button{color:#1688ff!important;background:transparent!important;border:2px solid #1688ff!important}
.vehicle-duty-fleet-label{background:#079d69!important;border:2px solid #fff!important;border-radius:8px!important;color:#fff!important;font-size:15px!important;font-weight:800!important;padding:5px 9px!important;box-shadow:0 2px 8px #0008!important}
.vehicle-duty-fleet-label:before{border-top-color:#fff!important}
#vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course-heading small{display:block!important;color:#aeb5b5!important;font-size:14px!important}

#vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course-heading{display:flex!important;justify-content:space-between!important;align-items:center!important;gap:12px!important;margin:0 0 16px!important;padding:0!important;border:0!important;background:transparent!important;color:#f1f3f3!important;font-size:17px!important;font-weight:650!important}
#vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course-heading small{display:block!important;flex:0 0 auto!important;color:#aeb5b5!important;font-size:14px!important;font-weight:500!important;white-space:nowrap!important}
#vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course.is-current .vehicle-duty-course-heading{justify-content:center!important}
#vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course.is-current .vehicle-duty-course-heading small{display:none!important}

/* Czas, dystans i rozwiń wstawione pomiędzy dwoma przystankami */
#vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline{position:relative!important}
#vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline:before{content:""!important;position:absolute!important;z-index:0!important;left:calc(94px + 8px + 17px)!important;top:24px!important;bottom:24px!important;width:4px!important;transform:translateX(-50%)!important;background:#087df0!important}
#vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline-stop:after{display:none!important;content:none!important}
#vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-course{display:grid!important;grid-template-columns:94px 34px minmax(0,1fr)!important;column-gap:8px!important;align-items:start!important;position:relative!important;z-index:1!important;margin:0!important;padding:0 0 20px!important;background:transparent!important}
#vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content{min-width:0!important;padding:0 0 4px!important}
#vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content .vehicle-duty-course-meta{margin:0 0 5px!important;color:#aeb5b5!important;font-size:14px!important;line-height:1.45!important}
#vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content .vehicle-duty-expand{justify-content:flex-start!important;margin:4px 0 8px!important;padding:4px 0!important}
#vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content .vehicle-duty-map-button{margin:2px 0 0!important}
#vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline-stop{z-index:1!important}
@media(max-width:520px){
 #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline:before{left:calc(82px + 8px + 15px)!important}
 #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-course{grid-template-columns:82px 30px minmax(0,1fr)!important}
 #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content .vehicle-duty-course-meta{font-size:13px!important}
}

/* Kurs na mapie pod drugim przystankiem, nadal wewnątrz ramki aktualnego kursu */
#vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content>.vehicle-duty-map-button{
 display:flex!important;justify-content:center!important;align-items:center!important;
 width:max-content!important;max-width:100%!important;min-height:44px!important;
 margin:8px auto 4px!important;padding:8px 18px!important;
 border:2px solid #1688ff!important;border-radius:6px!important;
 background:transparent!important;color:#1688ff!important;
 font-size:15px!important;font-weight:650!important;line-height:1.2!important;
}
#vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content .vehicle-duty-expand{
 display:flex!important;justify-content:flex-start!important;align-items:center!important;
 width:max-content!important;margin:6px 0 12px!important;padding:4px 0!important;
 color:#18bd63!important;background:transparent!important;border:0!important;
}
/* mapa kursu widoczna wewnątrz osi, jak w Czynaczas */

/* Dark Czynaczas-style brigade card: same proportions and order, black palette */
#vehicleDetailOverlay,#vehicleDetailOverlay .vehicle-detail-card,#vehicleDetailOverlay #vehicleDetailContent,
#vehicleDetailOverlay #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"],
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses,
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course,
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-break{
 background:#101112!important;background-color:#101112!important;
}
#vehicleDetailOverlay #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"]{color:#f1f3f3!important}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course{box-sizing:border-box!important;width:100%!important}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course.is-current{border:3px solid #10b94e!important;border-radius:0!important;background:#101112!important}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline-stop time,
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course-meta,
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-break span{color:#aeb5b5!important}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-stop-info,
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-stop-info strong,
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-break strong{color:#f1f3f3!important}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-course{display:grid!important;grid-template-columns:94px 34px minmax(0,1fr)!important;column-gap:8px!important;align-items:start!important;position:relative!important;z-index:1!important;margin:0!important;padding:0 0 20px!important;background:transparent!important}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content .vehicle-duty-course-meta{margin:0 0 5px!important;color:#aeb5b5!important;font-size:14px!important}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content .vehicle-duty-expand{display:flex!important;justify-content:flex-start!important;align-items:center!important;width:max-content!important;margin:6px 0 12px!important;padding:4px 0!important;color:#18bd63!important;background:transparent!important;border:0!important}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content>.vehicle-duty-map-button{display:flex!important;justify-content:center!important;align-items:center!important;width:max-content!important;max-width:100%!important;min-height:44px!important;margin:8px auto 4px!important;padding:8px 18px!important;border:2px solid #1688ff!important;border-radius:6px!important;background:transparent!important;color:#1688ff!important;font-size:15px!important;font-weight:650!important;line-height:1.2!important}
#vehicleDetailOverlay /* mapa kursu widoczna wewnątrz osi, jak w Czynaczas */
#vehicleDetailOverlay #vehicleDetailContent .vehicle-detail-tabs{display:grid!important;grid-template-columns:repeat(3,minmax(0,1fr))!important;width:100%!important;max-width:none!important;min-width:100%!important;gap:0!important;background:#101112!important;border-bottom:1px solid #343839!important}
#vehicleDetailOverlay #vehicleDetailContent .vehicle-detail-tabs button{width:100%!important;max-width:none!important;min-width:0!important;padding:14px 2px 11px!important;background:#101112!important;color:#aeb5b5!important;white-space:nowrap!important;text-align:center!important;font-size:clamp(10px,2.9vw,14px)!important}
#vehicleDetailOverlay #vehicleDetailContent .vehicle-detail-tabs button.active{color:#10b95b!important;border-bottom:3px solid #10b95b!important}
@media(max-width:520px){#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-course{grid-template-columns:82px 30px minmax(0,1fr)!important}}

/* Ostateczne odwzorowanie Czynaczas: identyczna kolejność i geometria, czarny motyw */
body.vehicle-detail-open #vehicleDetailOverlay .vehicle-detail-card,
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent,
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"],
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-detail-section,
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses,
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course,
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline,
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-course,
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-break{
 background:#101112!important;background-color:#101112!important;color:#f1f3f3!important;
}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"]{
 padding:12px 16px calc(28px + env(safe-area-inset-bottom))!important;overflow-x:hidden!important;
}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent .vehicle-detail-tabs{
 display:grid!important;grid-template-columns:repeat(3,minmax(0,1fr))!important;
 width:100%!important;max-width:none!important;min-width:100%!important;
 gap:0!important;margin:0 0 8px!important;padding:0!important;
 background:#101112!important;border-bottom:1px solid #343839!important;
}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent .vehicle-detail-tabs button{
 display:flex!important;align-items:center!important;justify-content:center!important;
 width:100%!important;max-width:none!important;min-width:0!important;box-sizing:border-box!important;
 margin:0!important;padding:14px 3px 11px!important;border:0!important;
 border-bottom:3px solid transparent!important;background:#101112!important;
 color:#aeb5b5!important;font-size:clamp(10px,2.9vw,15px)!important;
 line-height:1.15!important;font-weight:750!important;white-space:nowrap!important;
}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent .vehicle-detail-tabs button.active{
 color:#00b765!important;border-bottom-color:#00b765!important;
}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses{
 --duty-time-col:94px;--duty-pin-col:34px;--duty-gap:8px;
 display:flex!important;flex-direction:column!important;gap:0!important;
 width:100%!important;box-sizing:border-box!important;padding:4px 0 24px!important;
}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course{
 display:block!important;width:100%!important;box-sizing:border-box!important;
 margin:0!important;padding:18px 8px!important;border:0!important;border-radius:0!important;
 background:#101112!important;color:#f1f3f3!important;
}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course.is-current{
 margin:0 0 16px!important;padding:22px 14px!important;
 border:3px solid #10b94e!important;border-radius:0!important;
 background:#101112!important;box-shadow:none!important;
}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course-heading{display:none!important}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course.is-current .vehicle-duty-course-heading{
 display:flex!important;justify-content:center!important;align-items:center!important;
 margin:0 0 24px!important;padding:0!important;border:0!important;background:transparent!important;
 color:#f1f3f3!important;font-size:20px!important;font-weight:600!important;text-align:center!important;
}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course.is-current .vehicle-duty-course-heading small{display:none!important}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline{
 display:flex!important;flex-direction:column!important;gap:0!important;
 position:relative!important;width:100%!important;background:transparent!important;
}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline:before{
 content:""!important;display:block!important;position:absolute!important;z-index:1!important;
 left:calc(var(--duty-time-col) + var(--duty-gap) + var(--duty-pin-col)/2)!important;
 top:24px!important;bottom:24px!important;width:4px!important;
 transform:translateX(-50%)!important;background:#087df0!important;
}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline-stop{
 display:grid!important;grid-template-columns:var(--duty-time-col) var(--duty-pin-col) minmax(0,1fr)!important;
 column-gap:var(--duty-gap)!important;align-items:start!important;position:relative!important;
 min-height:84px!important;background:transparent!important;color:#f1f3f3!important;
}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline-stop:after{display:none!important;content:none!important}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline-stop time{
 display:block!important;padding:4px 0 0!important;text-align:center!important;
 color:#aeb5b5!important;font-size:17px!important;font-weight:400!important;
 font-variant-numeric:tabular-nums!important;white-space:nowrap!important;
}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-pin{
 display:block!important;position:relative!important;z-index:2!important;justify-self:center!important;
 width:18px!important;height:18px!important;margin:7px 0 0!important;
 border-radius:50% 50% 50% 0!important;transform:rotate(-45deg)!important;
 background:#087df0!important;box-shadow:none!important;
}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-pin:before{
 content:""!important;position:absolute!important;left:5px!important;top:5px!important;
 width:8px!important;height:8px!important;border-radius:50%!important;background:#fff!important;
}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-stop-info{
 display:block!important;min-width:0!important;padding:0 0 20px!important;
 color:#f1f3f3!important;font-size:17px!important;line-height:1.4!important;overflow-wrap:anywhere!important;
}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-stop-info strong{
 color:#f1f3f3!important;font-size:inherit!important;font-weight:400!important;
}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-stop-info small{
 display:block!important;margin-top:5px!important;color:#aeb5b5!important;font-size:13px!important;
}
/* Środkowy segment jest trzecią kolumną tej samej osi — pomiędzy pinezkami. */
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-course{
 display:grid!important;grid-template-columns:var(--duty-time-col) var(--duty-pin-col) minmax(0,1fr)!important;
 column-gap:var(--duty-gap)!important;align-items:start!important;position:relative!important;
 z-index:2!important;width:100%!important;box-sizing:border-box!important;
 margin:0!important;padding:0 0 20px!important;background:transparent!important;
}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-course>span{display:block!important;min-width:0!important}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content{
 display:block!important;grid-column:3!important;min-width:0!important;padding:0!important;
}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content .vehicle-duty-course-meta{
 display:block!important;margin:0 0 5px!important;padding:0!important;
 color:#aeb5b5!important;font-size:16px!important;line-height:1.5!important;
}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content .vehicle-duty-expand{
 display:flex!important;justify-content:flex-start!important;align-items:center!important;
 width:max-content!important;min-height:0!important;margin:4px 0 8px!important;padding:4px 0!important;
 border:0!important;background:transparent!important;color:#10bd58!important;
 font-size:16px!important;font-weight:600!important;
}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content .vehicle-duty-expand span{
 font-size:23px!important;line-height:1!important;
}
/* Kurs na mapie jest pod drugim przystankiem, a nie w segmencie środkowym. */
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content>.vehicle-duty-map-button{
 display:flex!important;justify-content:center!important;align-items:center!important;
 width:max-content!important;max-width:100%!important;min-height:44px!important;
 margin:8px auto 4px!important;padding:8px 18px!important;
 border:2px solid #1688ff!important;border-radius:6px!important;
 background:transparent!important;color:#1688ff!important;
 font-size:15px!important;font-weight:650!important;line-height:1.2!important;
}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-break{
 display:grid!important;grid-template-columns:var(--duty-time-col) var(--duty-pin-col) minmax(0,1fr)!important;
 column-gap:var(--duty-gap)!important;align-items:center!important;margin:0!important;padding:20px 0!important;
 border-top:1px solid #343839!important;border-bottom:1px solid #343839!important;
 background:#101112!important;color:#f1f3f3!important;
}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-break span{color:#aeb5b5!important;font-size:17px!important;text-align:center!important}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-break i{display:block!important;width:13px!important;height:13px!important;border-radius:50%!important;background:#aaa!important;justify-self:center!important}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-break strong{color:#f1f3f3!important;font-size:17px!important;font-weight:400!important}
@media(max-width:520px){
 body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"]{padding:10px 16px calc(26px + env(safe-area-inset-bottom))!important}
 body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses{--duty-time-col:82px;--duty-pin-col:30px;--duty-gap:8px}
 body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline-stop{min-height:78px!important}
 body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-stop-info{font-size:16px!important;padding-bottom:18px!important}
 body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course.is-current{padding:20px 12px!important}
 body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent .vehicle-detail-tabs button{padding:13px 2px 10px!important;font-size:clamp(10px,2.9vw,13px)!important}
}

/* Vehicle duty — dopracowany układ referencyjny Czynaczas */
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses{
  width:100%!important;max-width:100%!important;box-sizing:border-box!important;
  background:#101112!important;color:#f2f4f4!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course{
  width:100%!important;box-sizing:border-box!important;background:#101112!important;
  color:#f2f4f4!important;padding:16px 10px!important;margin:0!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course.is-current{
  border:2px solid #13b85a!important;border-radius:0!important;
  padding:18px 10px!important;margin:0 0 14px!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline{
  --duty-time-col:66px;--duty-pin-col:28px;--duty-gap:8px;
  display:flex!important;flex-direction:column!important;gap:0!important;
  width:100%!important;position:relative!important;background:transparent!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline:before{
  left:calc(var(--duty-time-col) + var(--duty-gap) + var(--duty-pin-col)/2)!important;
  width:3px!important;top:17px!important;bottom:17px!important;background:#087df0!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline-stop{
  display:grid!important;grid-template-columns:var(--duty-time-col) var(--duty-pin-col) minmax(0,1fr)!important;
  column-gap:var(--duty-gap)!important;align-items:start!important;min-height:72px!important;
  width:100%!important;box-sizing:border-box!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline-stop time{
  padding-top:2px!important;text-align:left!important;font-size:16px!important;
  line-height:1.35!important;color:#f2f4f4!important;font-weight:400!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-pin{
  width:14px!important;height:14px!important;margin:4px auto 0!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-pin:before{
  left:4px!important;top:4px!important;width:6px!important;height:6px!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-stop-info{
  padding:0 0 16px!important;font-size:16px!important;line-height:1.35!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-course{
  display:grid!important;grid-template-columns:var(--duty-time-col) var(--duty-pin-col) minmax(0,1fr)!important;
  column-gap:var(--duty-gap)!important;padding:0 0 16px!important;margin:0!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content{
  grid-column:3!important;display:flex!important;flex-direction:column!important;align-items:flex-start!important;
  gap:2px!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content .vehicle-duty-course-meta{
  font-size:14px!important;line-height:1.35!important;margin:0 0 3px!important;color:#c1c7c7!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content .vehicle-duty-expand{
  margin:2px 0 0!important;padding:3px 0!important;font-size:14px!important;min-height:0!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content>.vehicle-duty-map-button{
  margin:8px 0 2px calc(var(--duty-time-col) + var(--duty-pin-col) + 2*var(--duty-gap))!important;
  min-height:38px!important;padding:7px 14px!important;border-radius:0!important;
}
#vehicleDetailOverlay #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"],
#vehicleDetailOverlay #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-detail-section{
  background:#101112!important;color:#f2f4f4!important;
}
@media(max-width:520px){
 #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline{
  --duty-time-col:62px;--duty-pin-col:26px;--duty-gap:7px;
 }
 #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course{padding:14px 6px!important}
 #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course.is-current{padding:15px 6px!important}
}


/* Compact duty layout: krótsze wiersze, czytelne metadane, bez pustych odstępów */
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course{
 padding:8px 8px!important;margin:0!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course.is-current{
 padding:10px 8px!important;margin:0 0 8px!important;border-width:2px!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course.is-current .vehicle-duty-course-heading{
 margin:0 0 8px!important;font-size:16px!important;line-height:1.2!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline-stop{
 min-height:42px!important;align-items:start!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline:before{
 top:11px!important;bottom:11px!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline-stop time{
 padding-top:1px!important;font-size:14px!important;line-height:1.25!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-pin{
 width:12px!important;height:12px!important;margin:2px auto 0!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-pin:before{
 left:3px!important;top:3px!important;width:6px!important;height:6px!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-stop-info{
 padding:0 0 7px!important;font-size:14px!important;line-height:1.25!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-course{
 padding:0 0 7px!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content{
 gap:0!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content .vehicle-duty-course-meta{
 font-size:13px!important;line-height:1.25!important;margin:0 0 2px!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content .vehicle-duty-expand{
 margin:0!important;padding:1px 0!important;font-size:13px!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content>.vehicle-duty-map-button{
 min-height:32px!important;margin:4px 0 0 calc(var(--duty-time-col) + var(--duty-pin-col) + 2*var(--duty-gap))!important;
 padding:5px 10px!important;font-size:13px!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-break{
 padding:8px 0!important;
}
@media(max-width:520px){
 #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline{--duty-time-col:54px;--duty-pin-col:22px;--duty-gap:6px}
}


/* Rozkład brygadowy: kompaktowe karty i niebieskie akcenty */
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-course{padding:8px 6px!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-course.is-current{padding:10px 10px!important;margin-bottom:10px!important;border:2px solid #087df0!important;border-radius:4px!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-course.is-current .vehicle-duty-course-heading{margin-bottom:10px!important;color:#f2f4f4!important;font-size:17px!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-timeline-stop{min-height:48px!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-timeline-stop time{font-size:15px!important;padding-top:2px!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-pin{width:15px!important;height:15px!important;margin-top:5px!important;background:#087df0!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-pin:before{left:4px!important;top:4px!important;width:7px!important;height:7px!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-timeline-stop:not(:last-child):after{left:calc(94px + 8px + 17px)!important;top:20px!important;bottom:-4px!important;width:3px!important;background:#087df0!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-stop-info{padding-bottom:7px!important;font-size:15px!important;line-height:1.3!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-course-meta{margin:1px 0 0 calc(94px + 8px + 34px + 8px)!important;color:#b8c9df!important;font-size:13px!important;line-height:1.35!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-expand{margin:3px 0 7px calc(94px + 8px + 34px + 8px)!important;padding:3px 0!important;color:#1687ff!important;font-size:13px!important}
body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-map-button{display:block!important;margin:0 0 4px calc(94px + 8px + 34px + 8px)!important;padding:6px 10px!important;border:1px solid #087df0!important;border-radius:4px!important;background:#087df0!important;color:#fff!important;font-size:13px!important;font-weight:600!important}
@media(max-width:520px){
 body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-course.is-current{padding:9px 7px!important}
 body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-timeline-stop{min-height:44px!important;grid-template-columns:82px 30px minmax(0,1fr)!important}
 body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-timeline-stop:not(:last-child):after{left:calc(82px + 8px + 15px)!important}
 body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-course-meta,
 body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-expand,
 body.vehicle-detail-open #vehicleDetailContent .vehicle-duty-map-button{margin-left:calc(82px + 8px + 30px + 8px)!important}
}


/* Finalna korekta rozkładu brygadowego: zielona oś i przycisk, zwarte odstępy */
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline:before{
  background:#16a34a!important;
  top:8px!important;
  bottom:11px!important;
  width:3px!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline-stop.is-last .vehicle-duty-pin:after{
  content:""!important;
  position:absolute!important;
  z-index:2!important;
  left:4.5px!important;
  top:6px!important;
  width:3px!important;
  height:48px!important;
  background:#101112!important;
  pointer-events:none!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-pin{
  background:#16a34a!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-map-button{
  background:#16a34a!important;
  border:1px solid #16a34a!important;
  color:#fff!important;
  margin-top:2px!important;
  margin-bottom:0!important;
  min-height:30px!important;
  padding:4px 10px!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course-heading{
  margin-bottom:5px!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline-stop{
  min-height:36px!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-stop-info{
  padding-bottom:3px!important;
  line-height:1.2!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-course{
  padding-bottom:3px!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content .vehicle-duty-course-meta{
  margin:0 0 1px!important;
  line-height:1.2!important;
  color:#16a34a!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content .vehicle-duty-expand{
  margin:1px 0 0!important;
  padding:0!important;
}

/* Poprawka geometrii rozkładu brygadowego */
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline{position:relative!important}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline:before{
 content:""!important;display:block!important;position:absolute!important;z-index:0!important;
 left:calc(82px + 8px + 15px)!important;
 top:var(--duty-line-top,18px)!important;bottom:var(--duty-line-bottom,18px)!important;
 width:3px!important;transform:translateX(-50%)!important;background:#16a34a!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-pin{background:#16a34a!important}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-pin:after{display:none!important;content:none!important}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline-stop:after{display:none!important;content:none!important}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline-stop{min-height:30px!important;align-items:start!important}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-stop-info{padding:0 0 2px!important;line-height:1.15!important}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline-stop time{line-height:1.15!important;padding-top:0!important}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-course{
 padding:0 0 2px!important;margin:0!important;column-gap:8px!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content{gap:0!important;padding:0!important}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content .vehicle-duty-course-meta{
 margin:0 0 1px!important;padding:0!important;line-height:1.15!important;color:#16a34a!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content .vehicle-duty-expand{
 margin:1px 0 2px!important;padding:2px 0!important;min-height:0!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content>.vehicle-duty-map-button{
 display:flex!important;justify-content:center!important;align-items:center!important;
 width:max-content!important;max-width:100%!important;min-height:30px!important;
 margin:3px 0 0 calc(82px + 8px + 30px + 8px)!important;padding:5px 11px!important;
 border:1px solid #16a34a!important;border-radius:5px!important;
 background:#16a34a!important;color:#fff!important;font-size:13px!important;line-height:1.15!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course-heading{margin:0 0 5px!important}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course{padding:6px 7px!important}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course.is-current{padding:7px!important;margin-bottom:5px!important}
@media(max-width:520px){
 #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline:before{left:calc(82px + 8px + 15px)!important}
 #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content>.vehicle-duty-map-button{margin-left:calc(82px + 8px + 30px + 8px)!important}
}

/* Korekta końcowa osi i odstępów rozkładu brygadowego */
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline{
  position:relative!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline:before{
  content:""!important;display:block!important;position:absolute!important;z-index:0!important;
  left:calc(var(--duty-time-col,66px) + var(--duty-gap,8px) + var(--duty-pin-col,28px)/2)!important;
  top:var(--duty-line-top,0px)!important;
  bottom:var(--duty-line-bottom,0px)!important;
  width:3px!important;transform:translateX(-50%)!important;
  background:#16a34a!important;pointer-events:none!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline-stop:after,
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-pin:after{
  display:none!important;content:none!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-pin{
  position:relative!important;z-index:2!important;background:#16a34a!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline-stop{
  min-height:34px!important;align-items:start!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline-stop time{
  padding-top:1px!important;line-height:1.15!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-stop-info{
  padding:0 0 2px!important;line-height:1.15!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-course{
  padding:0 0 2px!important;margin:0!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content{
  gap:0!important;padding:0!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content .vehicle-duty-course-meta{
  margin:0 0 1px!important;line-height:1.15!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content .vehicle-duty-expand{
  min-height:0!important;margin:0 0 1px!important;padding:1px 0!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course-heading{
  margin:0 0 4px!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course{
  padding:6px 7px!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course.is-current{
  padding:7px!important;margin:0 0 5px!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content>.vehicle-duty-map-button{
  display:flex!important;justify-content:center!important;align-items:center!important;
  width:max-content!important;max-width:100%!important;min-height:30px!important;
  margin:2px 0 0 calc(var(--duty-time-col,66px) + var(--duty-pin-col,28px) + 2*var(--duty-gap,8px))!important;
  padding:4px 10px!important;border:1px solid #16a34a!important;border-radius:5px!important;
  background:#16a34a!important;color:#fff!important;font-size:13px!important;line-height:1.15!important;
}
@media(max-width:520px){
  #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline{
    --duty-time-col:54px;--duty-pin-col:22px;--duty-gap:6px;
  }
}


/* Precyzyjne spięcie osi z pinezkami oraz usunięcie pustej przestrzeni */
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline{
  --duty-time-col:94px;--duty-pin-col:34px;--duty-gap:8px;
  position:relative!important;display:flex!important;flex-direction:column!important;
  gap:0!important;padding:0!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline-stop,
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-course{
  display:grid!important;
  grid-template-columns:var(--duty-time-col) var(--duty-pin-col) minmax(0,1fr)!important;
  column-gap:var(--duty-gap)!important;
  min-height:0!important;height:auto!important;
  margin:0!important;padding:0!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline-stop{
  align-items:start!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline-stop .vehicle-duty-pin{
  grid-column:2!important;grid-row:1!important;justify-self:center!important;
  margin-top:3px!important;align-self:start!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-stop-info{
  grid-column:3!important;grid-row:1!important;
  padding:0!important;margin:0!important;line-height:1.15!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline-stop time{
  grid-column:1!important;grid-row:1!important;padding:0!important;margin:0!important;
  line-height:1.15!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-course{
  align-items:start!important;padding:0!important;margin:0!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content{
  grid-column:3!important;min-width:0!important;
  display:flex!important;flex-direction:column!important;align-items:flex-start!important;
  gap:0!important;padding:0!important;margin:0!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content .vehicle-duty-course-meta{
  margin:0 0 1px!important;padding:0!important;line-height:1.15!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content .vehicle-duty-expand{
  min-height:0!important;margin:1px 0 2px!important;padding:1px 0!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline:before{
  left:calc(var(--duty-time-col) + var(--duty-gap) + var(--duty-pin-col)/2)!important;
  top:var(--duty-line-top,0px)!important;
  bottom:auto!important;height:var(--duty-line-height,0px)!important;
  width:3px!important;background:#16a34a!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-pin{
  background:#16a34a!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline-stop:after,
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-pin:after{
  display:none!important;content:none!important;
}
#vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content>.vehicle-duty-map-button{
  margin:2px 0 0 calc(var(--duty-time-col) + var(--duty-gap) + var(--duty-pin-col) + var(--duty-gap))!important;
  min-height:30px!important;padding:4px 10px!important;
  border:1px solid #16a34a!important;border-radius:5px!important;
  background:#16a34a!important;color:#fff!important;
}
@media(max-width:520px){
  #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline{
    --duty-time-col:82px;--duty-pin-col:30px;--duty-gap:8px;
  }
}


/* Finalny kompaktowy układ rozkładu brygadowego */
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course.is-current{padding:9px 8px!important}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-course.is-current .vehicle-duty-course-heading{margin:0 0 8px!important}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline{display:flex!important;flex-direction:column!important;gap:0!important;padding:0!important;margin:0!important;position:relative!important}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline-stop,body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-course{min-height:0!important;height:auto!important;margin:0!important;padding:0!important;column-gap:8px!important}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-stop-info{padding:0!important;margin:0!important;line-height:1.15!important}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline-stop time{padding:0!important;margin:0!important;line-height:1.15!important}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-pin{background:#16a34a!important;margin-top:2px!important}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content{display:flex!important;flex-direction:column!important;align-items:flex-start!important;gap:0!important;padding:0!important;margin:0!important}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content .vehicle-duty-course-meta{margin:0!important;padding:0!important;line-height:1.2!important}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content .vehicle-duty-expand{margin:2px 0 3px!important;padding:1px 0!important;min-height:0!important}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline:before{content:""!important;position:absolute!important;z-index:0!important;left:calc(var(--duty-time-col,82px) + var(--duty-gap,8px) + var(--duty-pin-col,30px)/2)!important;top:var(--duty-line-top,0px)!important;bottom:auto!important;height:var(--duty-line-height,0px)!important;width:3px!important;transform:translateX(-50%)!important;background:#16a34a!important}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content>.vehicle-duty-map-button{display:flex!important;width:max-content!important;max-width:100%!important;min-height:30px!important;margin:3px 0 0 calc(var(--duty-time-col,82px) + var(--duty-gap,8px) + var(--duty-pin-col,30px) + var(--duty-gap,8px))!important;padding:4px 10px!important;border:1px solid #16a34a!important;border-radius:5px!important;background:#16a34a!important;color:#fff!important}

/* Pinezki przystanków pozostają widoczne na osi rozkładu brygadowego. */

/* Karta pojazdu pozostaje na wierzchu, ale mapa ma być widoczna pod spodem. */
#vehicleDetailOverlay.open .vehicle-detail-backdrop{
 background:rgba(12,24,42,.045)!important;
 backdrop-filter:none!important;
 -webkit-backdrop-filter:none!important;
}

/* Przystanki: białe wypełnienie, zielony obrys i widoczny zielony piktogram. */
#map .leaflet-marker-icon.stop-marker .stop-icon,#map .leaflet-div-icon.stop-marker .stop-icon{
 display:grid!important;place-items:center!important;box-sizing:border-box!important;width:32px!important;height:32px!important;min-width:32px!important;min-height:32px!important;border:2px solid #079b70!important;border-radius:50%!important;background:#fff!important;color:#079b70!important;box-shadow:0 1px 5px rgba(0,0,0,.35)!important;padding:0!important;
}
#map .leaflet-marker-icon.stop-marker .stop-icon svg,#map .leaflet-div-icon.stop-marker .stop-icon svg{
 display:block!important;visibility:visible!important;opacity:1!important;width:19px!important;height:19px!important;color:#079b70!important;
}
body.vehicle-detail-open #mapa,body.vehicle-detail-open #mapa.active,body.vehicle-detail-open #mapa .map-layout,body.vehicle-detail-open #map{
 display:block!important;visibility:visible!important;opacity:1!important;
}
body.vehicle-detail-open .vehicle-detail-overlay{background:transparent!important;}
body.vehicle-detail-open .vehicle-detail-card{height:64dvh!important;max-height:90dvh!important;}
@media(max-width:520px){body.vehicle-detail-open .vehicle-detail-card{height:64dvh!important;max-height:90dvh!important;}}


/* Rozkład brygadowy: zielone pinezki i zielona linia łącząca kolejne przystanki. */
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-timeline-stop .vehicle-duty-pin{
 background:#12a85b!important;
 border:0!important;
 box-shadow:none!important;
}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-timeline-stop .vehicle-duty-pin:before{
 background:#fff!important;
}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-timeline-stop .vehicle-duty-pin:after{
 background:#12a85b!important;
}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-timeline-stop:not(:last-child):after{
 background:#12a85b!important;
}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-timeline-stop:not(:last-child) .vehicle-duty-pin:after{
 background:#12a85b!important;
}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-break i{
 background:#12a85b!important;
}


/* FINAL FIX: zielone pinezki i ciągłe zielone łączenie w rozkładzie brygadowym.
   Reguły są na końcu arkusza, aby nadpisać wcześniejsze niebieskie style. */
body.vehicle-detail-open #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-pin{
 background:#12a85b!important;
 border:0!important;
 box-shadow:none!important;
}
body.vehicle-detail-open #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-pin:before{
 background:#fff!important;
}
body.vehicle-detail-open #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-pin:after{
 content:none!important;
 display:none!important;
}
body.vehicle-detail-open #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-timeline-stop:not(:last-child):after{
 content:""!important;
 display:block!important;
 position:absolute!important;
 z-index:1!important;
 left:calc(94px + 8px + 17px)!important;
 top:25px!important;
 bottom:-7px!important;
 width:4px!important;
 transform:translateX(-50%)!important;
 background:#12a85b!important;
}

/* Transportie — układ rozkładu brygadowego wzorowany na Czynaczas, w ciemnym motywie. */
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"]{
 background:#101112!important;color:#f1f3f3!important;
}
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-jump{
 display:block!important;width:min(100%,390px)!important;margin:8px auto 18px!important;
 padding:13px 12px!important;border:0!important;border-radius:6px!important;
 background:#16a34a!important;color:#fff!important;font-size:14px!important;
 font-weight:750!important;text-align:center!important;box-shadow:0 2px 6px #0005!important;
}
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-source{
 color:#9ca3a3!important;font-size:11px!important;margin:0 0 8px!important;
}
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-current-note{
 color:#aeb5b5!important;font-size:12px!important;margin:0 0 8px!important;
}
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-courses{
 display:flex!important;flex-direction:column!important;gap:0!important;
 padding:0 16px 24px!important;
}
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-course,
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-course.is-current{
 width:100%!important;margin:0!important;padding:16px 0 22px!important;
 border:0!important;border-bottom:1px solid #343839!important;border-radius:0!important;
 background:transparent!important;box-shadow:none!important;color:#f1f3f3!important;
}
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-course-heading{
 display:none!important;
}
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-timeline{
 --duty-time-col:82px;--duty-pin-col:30px;--duty-gap:8px;
 display:flex!important;flex-direction:column!important;gap:0!important;
 position:relative!important;width:100%!important;padding:0!important;margin:0!important;
}
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-timeline-stop{
 display:grid!important;grid-template-columns:var(--duty-time-col) var(--duty-pin-col) minmax(0,1fr)!important;
 column-gap:var(--duty-gap)!important;align-items:start!important;position:relative!important;
 min-height:54px!important;height:auto!important;padding:0!important;margin:0!important;
 color:#f1f3f3!important;
}
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-timeline-stop time{
 display:block!important;padding:1px 0 0!important;margin:0!important;text-align:center!important;
 color:#aeb5b5!important;font-size:17px!important;line-height:1.2!important;
 font-variant-numeric:tabular-nums!important;white-space:nowrap!important;
}
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-stop-info,
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-stop-info strong{
 color:#f1f3f3!important;font-size:17px!important;line-height:1.3!important;font-weight:450!important;
}
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-stop-info small{
 color:#aeb5b5!important;
}
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-pin{
 display:block!important;position:relative!important;z-index:2!important;justify-self:center!important;
 width:20px!important;height:20px!important;margin:1px 0 0!important;
 border:0!important;border-radius:50% 50% 50% 0!important;transform:rotate(-45deg)!important;
 background:#087c4b!important;box-shadow:none!important;
}
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-pin:before{
 content:""!important;display:block!important;position:absolute!important;
 left:6px!important;top:6px!important;width:8px!important;height:8px!important;
 border-radius:50%!important;background:#fff!important;
}
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-pin:after,
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-timeline-stop:after{
 display:none!important;content:none!important;
}
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-timeline:before{
 content:""!important;display:block!important;position:absolute!important;z-index:1!important;
 left:calc(var(--duty-time-col) + var(--duty-gap) + var(--duty-pin-col)/2)!important;
 top:var(--duty-line-top,0px)!important;height:var(--duty-line-height,0px)!important;
 bottom:auto!important;width:4px!important;transform:translateX(-50%)!important;
 background:#087c4b!important;border-radius:4px!important;pointer-events:none!important;
}
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-mid-course{
 display:grid!important;grid-template-columns:var(--duty-time-col) var(--duty-pin-col) minmax(0,1fr)!important;
 column-gap:var(--duty-gap)!important;align-items:start!important;min-height:0!important;
 height:auto!important;margin:0!important;padding:0!important;position:relative!important;
}
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-mid-course>span{
 display:none!important;
}
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-mid-content{
 grid-column:3!important;display:flex!important;flex-direction:column!important;
 align-items:flex-start!important;gap:0!important;padding:0!important;margin:0!important;
}
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-course-meta{
 margin:0!important;padding:0!important;color:#aeb5b5!important;
 font-size:16px!important;line-height:1.35!important;
}
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-expand{
 display:flex!important;align-items:center!important;justify-content:flex-start!important;
 gap:8px!important;margin:8px 0 10px!important;padding:0!important;border:0!important;
 background:transparent!important;color:#16a34a!important;font-size:16px!important;font-weight:700!important;
}
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-mid-content>.vehicle-duty-map-button{
 display:inline-flex!important;align-items:center!important;justify-content:center!important;
 width:auto!important;max-width:100%!important;min-height:38px!important;
 margin:8px 0 0!important;
 padding:7px 12px!important;border:1px solid #087c4b!important;border-radius:6px!important;
 background:transparent!important;color:#16a34a!important;font-size:15px!important;font-weight:650!important;
}
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-break{
 display:grid!important;grid-template-columns:var(--duty-time-col,82px) var(--duty-pin-col,30px) minmax(0,1fr)!important;
 column-gap:var(--duty-gap,8px)!important;align-items:center!important;
 margin:0!important;padding:17px 0!important;border-top:1px solid #343839!important;
 border-bottom:1px solid #343839!important;background:transparent!important;color:#f1f3f3!important;
}
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-break span{
 color:#aeb5b5!important;font-size:17px!important;text-align:center!important;
}
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-break i{
 width:13px!important;height:13px!important;border-radius:50%!important;
 background:#aeb5b5!important;justify-self:center!important;box-shadow:none!important;
}
#vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-break strong{
 color:#f1f3f3!important;font-size:17px!important;font-weight:450!important;
}
@media(max-width:520px){
 #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-courses{padding:0 14px 22px!important}
 #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-timeline{--duty-time-col:82px;--duty-pin-col:30px;--duty-gap:8px}
 #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-timeline-stop{min-height:52px!important}
 #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-stop-info,
 #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-stop-info strong{font-size:16px!important}
 #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-course-meta{font-size:15px!important}
 #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-mid-content>.vehicle-duty-map-button{font-size:14px!important}
}


/* Finalne reguły osi rozkładu brygadowego — nadpisują starsze warianty. */
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline{--duty-time-col:82px;--duty-pin-col:30px;--duty-gap:8px;position:relative!important;display:flex!important;flex-direction:column!important}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline-stop{display:grid!important;grid-template-columns:var(--duty-time-col) var(--duty-pin-col) minmax(0,1fr)!important;column-gap:var(--duty-gap)!important;align-items:start!important}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-pin{visibility:visible!important;display:block!important;position:relative!important;z-index:2!important;justify-self:center!important;width:18px!important;height:18px!important;margin:2px 0 0!important;border:0!important;border-radius:50% 50% 50% 0!important;transform:rotate(-45deg)!important;background:#087c4b!important;box-shadow:none!important}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-pin:before{visibility:visible!important;content:""!important;display:block!important;position:absolute!important;left:5px!important;top:5px!important;width:8px!important;height:8px!important;border-radius:50%!important;background:#fff!important}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-pin:after{display:none!important;content:none!important}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline-stop:after{display:none!important;content:none!important;background:none!important}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline:before{content:""!important;display:block!important;position:absolute!important;z-index:1!important;left:calc(var(--duty-time-col) + var(--duty-gap) + var(--duty-pin-col)/2)!important;top:var(--duty-line-top,0px)!important;height:var(--duty-line-height,0px)!important;bottom:auto!important;width:3px!important;transform:translateX(-50%)!important;background:#087c4b!important;border-radius:3px!important;pointer-events:none!important}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-mid-content>.vehicle-duty-map-button{display:inline-flex!important;visibility:visible!important;align-items:center!important;justify-content:center!important;width:max-content!important;max-width:100%!important;min-height:34px!important;margin:8px 0 2px 0!important;padding:5px 12px!important;border:1px solid #087c4b!important;border-radius:5px!important;background:transparent!important;color:#16a34a!important;font-size:14px!important;font-weight:650!important}
@media(max-width:520px){body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent #vehicleBrigadeCourses .vehicle-duty-timeline{--duty-time-col:82px;--duty-pin-col:30px;--duty-gap:8px}}


/* Vehicle details overlay: keep the live map visible and draggable behind the card. */
body.vehicle-detail-open #mapa{
  display:block!important;visibility:visible!important;opacity:1!important;
  position:fixed!important;inset:0!important;z-index:1!important;
}
body.vehicle-detail-open #mapa .map-layout,
body.vehicle-detail-open #mapa .map-layout>.surface,
body.vehicle-detail-open #map{
  display:block!important;visibility:visible!important;opacity:1!important;
  pointer-events:auto!important;touch-action:pan-x pan-y!important;
}
body.vehicle-detail-open #mapa.active,
body.vehicle-detail-open #mapa.active .map-layout,
body.vehicle-detail-open #mapa.active .map-layout>.surface,
body.vehicle-detail-open #mapa.active #map{
  width:100vw!important;height:100dvh!important;min-height:100dvh!important;
  display:block!important;visibility:visible!important;opacity:1!important;
}
body.vehicle-detail-open .vehicle-detail-overlay,
body.vehicle-detail-open .vehicle-detail-overlay.open{
  z-index:5000!important;pointer-events:none!important;background:transparent!important;
}
body.vehicle-detail-open .vehicle-detail-backdrop{
  pointer-events:none!important;background:transparent!important;backdrop-filter:none!important;
}
body.vehicle-detail-open .vehicle-detail-card{
  position:relative!important;z-index:5001!important;pointer-events:auto!important;touch-action:pan-y!important;
}


/* Vehicle sheet: keep the map interactive outside the card. */
.vehicle-detail-overlay.open{pointer-events:none!important}
.vehicle-detail-overlay.open .vehicle-detail-backdrop{pointer-events:none!important;background:transparent!important;backdrop-filter:none!important}
.vehicle-detail-overlay.open .vehicle-detail-card{pointer-events:auto!important;position:relative;z-index:2}
body.vehicle-detail-open #mapa,
body.vehicle-detail-open #mapa.active,
body.vehicle-detail-open #mapa .map-layout,
body.vehicle-detail-open #mapa .map-layout>.surface,
body.vehicle-detail-open #mapa #map{
 display:block!important;visibility:visible!important;opacity:1!important;
 position:fixed!important;inset:0!important;width:100vw!important;
 height:100dvh!important;min-height:100dvh!important;
}
body.vehicle-detail-open #mapa #map{z-index:1!important;pointer-events:auto!important}
body.vehicle-detail-open .vehicle-detail-overlay.open{background:transparent!important;backdrop-filter:none!important}
/* Stabilne warstwy mapy pod kartą pojazdu (także Safari/iOS). */
body.vehicle-detail-open #mapa,body.vehicle-detail-open #mapa.active{position:fixed!important;inset:0!important;width:100vw!important;height:100dvh!important;z-index:1!important;display:block!important;visibility:visible!important;opacity:1!important;overflow:visible!important}
body.vehicle-detail-open #mapa .map-layout,body.vehicle-detail-open #mapa .map-layout>.surface,body.vehicle-detail-open #mapa #map{position:absolute!important;inset:0!important;width:100%!important;height:100%!important;min-height:100%!important;display:block!important;visibility:visible!important;opacity:1!important}
body.vehicle-detail-open #mapa #map{z-index:1!important}
body.vehicle-detail-open .vehicle-detail-overlay.open{position:fixed!important;inset:0!important;z-index:5000!important;display:flex!important;align-items:flex-end!important;justify-content:center!important;padding:0!important;background:transparent!important;pointer-events:none!important}
body.vehicle-detail-open .vehicle-detail-backdrop{display:none!important}
body.vehicle-detail-open .vehicle-detail-card{position:relative!important;z-index:5001!important;pointer-events:auto!important;max-height:82dvh!important;}
@media(min-width:851px){body.vehicle-detail-open .vehicle-detail-overlay.open{align-items:center!important;justify-content:flex-end!important;padding:18px 22px!important}body.vehicle-detail-open .vehicle-detail-card{max-height:calc(100dvh - 36px)!important}}

/* Końcowe uporządkowanie karty pojazdu: stabilne zakładki i zielony rozkład brygady. */
#vehicleDetailOverlay.open{display:flex!important;visibility:visible!important;opacity:1!important;pointer-events:none!important}
#vehicleDetailOverlay .vehicle-detail-card{display:flex!important;flex-direction:column!important;min-height:0!important;overflow:hidden!important;pointer-events:auto!important}
#vehicleDetailContent{display:flex!important;flex-direction:column!important;min-height:0!important;flex:1 1 auto!important;overflow:hidden!important;background:#101112!important;color:#f1f3f3!important}
#vehicleDetailContent>.vehicle-detail-head,#vehicleDetailContent>.vehicle-detail-meta{flex:0 0 auto!important}
#vehicleDetailContent>.vehicle-detail-tabs{position:sticky!important;top:0!important;flex:0 0 auto!important;z-index:20!important;background:#101112!important}
#vehicleDetailContent>.vehicle-tab-panel.active{display:block!important;flex:1 1 auto!important;min-height:0!important;overflow-y:auto!important;overflow-x:hidden!important;overscroll-behavior:contain!important;-webkit-overflow-scrolling:touch!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="route"] .vehicle-detail-stops{max-height:none!important;overflow:visible!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"]{background:#101112!important;color:#f1f3f3!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-course,#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-course.is-current{background:#101112!important;color:#f1f3f3!important;border:0!important;box-shadow:none!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-pin{background:#00a56a!important;border-color:#00a56a!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-pin:before{background:#101112!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-timeline:before{background:#00a56a!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-timeline-stop:after,#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-timeline-stop .vehicle-duty-pin:after{background:#00a56a!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-course-meta{color:#c6ceca!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-map-button{background:#078b50!important;color:#fff!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-expand{color:#00bd70!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-break{border-color:#343839!important;color:#c6ceca!important}
#vehicleDetailContent>.vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-break strong{color:#f1f3f3!important}
@media(max-width:850px){#vehicleDetailOverlay .vehicle-detail-card{height:76dvh!important;max-height:94dvh!important;border-radius:20px 20px 0 0!important}}
@media(min-width:851px){#vehicleDetailOverlay .vehicle-detail-card{height:min(82dvh,850px)!important;max-height:calc(100dvh - 36px)!important;width:min(620px,calc(100vw - 340px))!important;border-radius:20px!important}}


/* Nadpisanie starszych, bardziej szczegółowych reguł kolorów rozkładu brygady. */
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-pin{background:#00a56a!important;border-color:#00a56a!important}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-pin:before{background:#101112!important}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-timeline:before{background:#00a56a!important}
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-timeline-stop:after,
body.vehicle-detail-open #vehicleDetailOverlay #vehicleDetailContent .vehicle-tab-panel[data-vehicle-panel="brigade"] .vehicle-duty-timeline-stop .vehicle-duty-pin:after{background:#00a56a!important}

</style>
</head>
<body class="menu-closed">

<div id="mapTopBar" role="banner"><span class="map-brand-logo" aria-hidden="true"><img class="transportie-logo-img" src="/transportie-icon.png?v=6" alt=""></span><select id="transportieCity" class="topbar-city-picker" aria-label="Wybierz miasto" onchange="changeTransportieCity(this.value)"><option value="gdansk">Gdańsk</option><option value="gdynia">Gdynia</option></select></div>
<button id="menuToggle" onclick="toggleMenu()" aria-label="Otwórz lub zamknij menu">☰</button>
<button id="panelBack" type="button" onclick="goBackPanel()" aria-label="Wróć do poprzedniego panelu" title="Wróć">‹</button>\n

<div id="mapZoom" aria-label="Przybliżenie mapy"><button type="button" onclick="zoomMap(1)" aria-label="Przybliż">+</button><button type="button" onclick="zoomMap(-1)" aria-label="Oddal">−</button></div>
<button id="myLocation" onclick="locateUser()" aria-label="Pokaż moją lokalizację"><span class="loc-icon" aria-hidden="true"><svg viewBox="0 0 32 32" width="27" height="27" fill="none" xmlns="http://www.w3.org/2000/svg"><circle cx="16" cy="16" r="9" stroke="currentColor" stroke-width="2.2"/><circle cx="16" cy="16" r="3.2" fill="currentColor"/><path d="M16 2.5v6M16 23.5v6M2.5 16h6M23.5 16h6" stroke="currentColor" stroke-width="2.2" stroke-linecap="round"/></svg></span></button>
<header>
 <div class="brand"><div class="logo"><img class="transportie-logo-img" src="/transportie-icon.png?v=6" alt="Transportie"></div><div><h1>Transportie</h1><div class="subtitle">Gdańsk · tracker komunikacji miejskiej</div></div></div>
 <div class="live-pill"><span class="dot"></span><span id="connection">Łączenie z GPS</span></div>
</header>
<nav>
 <div class="nav-brand"><div class="nav-brand-icon"><img class="transportie-logo-img" src="/transportie-icon.png?v=6" alt=""></div><div><strong>Transportie</strong><small>Gdańsk · komunikacja miejska</small></div></div>
 <button class="active" onclick="showSection('mapa',this)">▦ Mapa</button>
 <button onclick="showSection('ulubione',this)">⭐ Ulubione</button>
 <button onclick="showSection('wyjechalo',this)">🚌 Co wyjechało</button>
 <button onclick="showSection('linia',this)">🔎 Pojazdy na linii</button>
 <button onclick="showSection('wyszukiwarka',this)">🔍 Wyszukiwarka pojazdów</button>
 <button onclick="showSection('odjazdy',this)">🚏 Odjazdy z przystanku</button>
 <button onclick="showSection('rozklady',this)">▤ Rozkłady jazdy</button>
 <button onclick="showSection('ustawienia',this)">⚙️ Ustawienia</button>
 <button id="fleetDatabaseNavButton" onclick="showSection('baza',this)">🚍 Baza pojazdów ZTM Gdańsk</button>
 <button onclick="showSection('konto',this)">👤 Konto</button>
 <button id="adminNavButton" style="display:none" onclick="showSection('administracja',this)">🛡️ Administracja</button>
 <a class="nav-instagram" href="https://www.instagram.com/boruwkowlosa/" target="_blank" rel="noopener noreferrer"><svg class="instagram-glyph" viewBox="0 0 24 24" aria-hidden="true"><rect x="3" y="3" width="18" height="18" rx="5" fill="none" stroke="url(#igGradient)" stroke-width="2"/><circle cx="12" cy="12" r="4.2" fill="none" stroke="url(#igGradient)" stroke-width="2"/><circle cx="17.6" cy="6.6" r="1.25" fill="url(#igGradient)"/><defs><linearGradient id="igGradient" x1="3" y1="21" x2="21" y2="3" gradientUnits="userSpaceOnUse"><stop stop-color="#feda75"/><stop offset=".35" stop-color="#fa7e1e"/><stop offset=".68" stop-color="#d62976"/><stop offset="1" stop-color="#4f5bd5"/></linearGradient></defs></svg><span>@boruwkowlosa</span></a>
</nav>
<div id="bottomNav" class="bottom-nav" aria-label="Nawigacja główna">
 <button type="button" onclick="showBottomSection('ulubione',this)"><span class="nav-icon" aria-hidden="true"><svg viewBox="0 0 32 32"><path d="M16 3.5 19.8 11.2 28.3 12.4 22.1 18.4 23.6 26.9 16 22.9 8.4 26.9 9.9 18.4 3.7 12.4 12.2 11.2Z" fill="currentColor" stroke="currentColor" stroke-linejoin="round"/></svg></span><small>Ulubione</small></button>
 <button type="button" onclick="showBottomSection('wyjechalo',this)"><span class="nav-icon" aria-hidden="true"><svg viewBox="0 0 32 32"><rect x="5" y="4" width="22" height="23" rx="4" fill="none" stroke="currentColor" stroke-width="2.5"/><path d="M7 10h18M10 7v7m12-7v7M9 18h5m4 0h5M9 23h3m8 0h3M10 27v2m12-2v2" stroke="currentColor" stroke-width="2" stroke-linecap="round"/><circle cx="10" cy="27" r="1.5" fill="currentColor"/><circle cx="22" cy="27" r="1.5" fill="currentColor"/></svg></span><small>Pojazdy</small></button>
 <button type="button" class="active" onclick="showBottomSection('mapa',this)"><span class="nav-icon" aria-hidden="true"><svg viewBox="0 0 32 32"><path d="M16 29s10-10.1 10-17A10 10 0 1 0 6 12c0 6.9 10 17 10 17Z" fill="currentColor"/><circle cx="16" cy="12" r="4" fill="#dce8fa"/></svg></span><small>Mapa</small></button>
 <button type="button" onclick="showBottomSection('rozklady',this)"><span class="nav-icon" aria-hidden="true"><svg viewBox="0 0 32 32"><rect x="4" y="6" width="24" height="22" rx="3" fill="none" stroke="currentColor" stroke-width="2.5"/><path d="M4 12h24M10 3v6m12-6v6M9 17h4m6 0h4M9 22h4m6 0h4" stroke="currentColor" stroke-width="2.2" stroke-linecap="round"/></svg></span><small>Rozkłady</small></button>
 <button type="button" onclick="toggleMenu()"><span class="nav-icon" aria-hidden="true"><svg viewBox="0 0 32 32"><path d="M4 8h24M4 16h24M4 24h24" stroke="currentColor" stroke-width="3" stroke-linecap="round"/></svg></span><small>Menu</small></button>
</div>
<main>
<section id="mapa" class="active">
 <div class="section-head"><div><h2>Mapa pojazdów</h2><div class="hint">Pozycje GPS aktualizowane automatycznie</div></div></div>
 
 <div id="stopDeparturesOverlay" class="stop-departures-overlay" aria-hidden="true"><div class="stop-departures-backdrop" onclick="closeStopDepartures()"></div><article class="stop-departures-card" role="dialog" aria-modal="true" aria-label="Odjazdy z przystanku"><div class="stop-departures-grabber" aria-label="Przeciągnij, aby zmienić wysokość karty"></div><div id="stopDeparturesContent"></div></article></div>
  <div id="vehicleDetailOverlay" class="vehicle-detail-overlay" aria-hidden="true"><div class="vehicle-detail-backdrop" onclick="closeVehicleDetails()"></div><article class="vehicle-detail-card" role="dialog" aria-modal="true" aria-label="Szczegóły pojazdu"><button class="vehicle-detail-close" type="button" onclick="closeVehicleDetails()" aria-label="Zamknij kartę pojazdu">×</button><div class="vehicle-detail-grabber"></div><div id="vehicleDetailContent"></div></article></div>
 <div class="map-layout">
  <div class="surface"><div id="map"></div></div>
  <aside class="map-side">
   
  </aside>
 </div>
</section>
<section id="wyszukiwarka">
  <div class="section-head"><div><h2>Wyszukiwarka pojazdów</h2><div class="hint">Szukaj po linii, brygadzie, numerze taborowym lub kierunku</div></div></div>
  <div id="mapVehicleSearchPanel" class="surface">
   <div class="map-search-input-wrap"><span aria-hidden="true">⌕</span><input id="mapVehicleSearch" type="search" placeholder="Szukaj pojazdu: linia, brygada, numer taborowy…" autocomplete="off" oninput="searchMapVehicles()" aria-label="Wyszukiwarka pojazdów"><button type="button" id="clearMapVehicleSearch" onclick="clearMapVehicleSearch()" aria-label="Wyczyść wyszukiwanie">×</button></div>
   <div id="gpsConnectionStatus" class="gps-connection-status is-connecting" role="status" aria-live="polite"><i aria-hidden="true"></i><span>Łączenie GPS…</span></div>
   <div id="mapVehicleSearchResults" style="display:none;max-height:min(55vh,520px);overflow-y:auto;margin-top:7px"></div>
  </div>
 </section>
<section id="ulubione">
 <div class="section-head"><div><h2>Ulubione pojazdy</h2><div class="hint">Twoja prywatna lista zapisanych numerów taborowych</div></div></div>
 <div class="surface"><div class="toolbar"><input id="favoriteInput" placeholder="Wpisz numer taborowy"><button class="primary" onclick="addFavorite()">＋ Dodaj pojazd</button></div><div id="favoritesTable"></div><div class="small-note">Na tym etapie lista zapisuje się lokalnie w tej przeglądarce. Konto i synchronizację między urządzeniami dodamy w kolejnym etapie.</div></div>
</section>
<section id="komunikaty">
 <div class="section-head"><div><h2>Komunikaty</h2><div class="hint">Informacje dotyczące funkcjonowania komunikacji miejskiej</div></div></div>
 <div class="surface"><div class="toolbar"><div id="announcementsStatus" class="small-note">Komunikaty ZTM — ładowanie…</div><button type="button" class="secondary" onclick="loadAnnouncements(true)">Odśwież</button></div><div id="announcementsList"><div class="empty">Pobieranie oficjalnych komunikatów ZTM…</div></div></div>
</section>
<section id="wyjechalo">
 <div class="section-head"><div><h2>Co wyjechało?</h2><div class="hint">Planowane godziny wyjazdu z pierwszego przystanku i zjazdu na końcowym przystanku</div></div></div>
 <div class="surface">
  <div class="departed-carrier-tabs" role="tablist" aria-label="Wybierz przewoźnika">
   <button type="button" class="active" data-departed-carrier="GAiT" role="tab" aria-selected="true">GAiT</button>
   <button type="button" data-departed-carrier="PKS Gdańsk" role="tab" aria-selected="false">PKS Gdańsk</button>
   <button type="button" data-departed-carrier="Relobus" role="tab" aria-selected="false">Relobus</button>
  </div>
  <div class="toolbar"><input id="fleetFilter" placeholder="Filtruj po numerze taborowym lub brygadzie" oninput="renderActiveTable()"></div>
  <div id="activeTable"><div class="empty">Pobieranie dzisiejszych wyjazdów…</div></div>
 </div>
</section>
<section id="linia">
 <div class="section-head"><div><h2>Pojazdy na linii</h2><div class="hint">Wyszukaj pojazdy przypisane aktualnie do wybranej linii</div></div></div>
 <div class="surface vehicle-lines-surface">
   <div class="toolbar"><input id="lineSearch" type="search" placeholder="Filtruj linie, np. 12" oninput="renderVehicleLines()"></div>
   <div class="small-note">Wybierz linię ZTM Gdańsk, aby zobaczyć pojazdy i godziny ich dzisiejszej pracy.</div>
   <div id="lineResults"><div class="empty">Pobieranie pełnej listy linii ZTM…</div></div>
  </div>
</section>
<section id="odjazdy">
 <div class="section-head"><div><h2>Odjazdy z przystanku</h2><div class="hint">Wybierz przystanek lub kliknij zieloną ikonę na mapie</div></div></div>
 <div class="surface departures-card stop-departure-card">
  <label class="small-note" for="stopSearch">Wyszukaj przystanek</label>
  <input id="stopSearch" type="search" placeholder="Nazwa przystanku lub numer…" oninput="searchStops()">
  <div id="stopSearchResults" class="stop-search-results"><div class="empty">Ładowanie przystanków ZTM…</div></div>
  <div id="selectedStopDepartures" class="selected-stop-departures"><div class="empty">Wpisz nazwę przystanku i wybierz go z listy, aby zobaczyć aktualne odjazdy ZTM.</div></div>
 </div>
</section>
<section id="rozklady">
 <div class="section-head"><div><h2>Rozkłady jazdy</h2><div class="hint">Wybierz rodzaj transportu, linię, kierunek i dzień</div></div></div>
 <div class="surface schedule-browser">
  <div class="schedule-toolbar"><div><label class="small-note" for="scheduleDate">Rozkład jazdy na</label><input id="scheduleDate" type="date" onchange="reloadSelectedScheduleDate()"></div><label class="schedule-search"><span class="small-note">Szukaj linii</span><input id="routeSearch" type="search" placeholder="Numer lub kierunek…" oninput="filterScheduleLines()"></label></div>
  <div id="routeSearchResults" class="schedule-line-groups"><div class="empty">Ładowanie listy linii ZTM…</div></div>
  <div id="selectedLineSchedule" class="departures-list schedule-view-hidden"></div>
 </div>
</section>
<section id="ustawienia">
 <div class="section-head"><div><h2>Ustawienia mapy</h2><div class="hint">Dostosuj etykiety pojazdów do swoich preferencji</div></div></div>
 <div class="surface"><div class="settings-grid">
  <label class="check"><input type="checkbox" id="showLine" checked onchange="saveLabelSettings()"> Numer linii</label>
  <label class="check"><input type="checkbox" id="showBrigade" onchange="saveLabelSettings()"> Numer brygady</label>
  <label class="check"><input type="checkbox" id="showFleet" checked onchange="saveLabelSettings()"> Numer taborowy</label>
 </div><p class="small-note">Widoczne będą wyłącznie dane potwierdzone w źródłach ZTM.</p><div class="theme-setting"><h3>Wygląd aplikacji</h3><p class="small-note">Wybierz motyw Transportie.</p><div class="theme-options"><button type="button" id="themeLight" onclick="setTheme('light')" aria-pressed="false">☀️ Jasny</button><button type="button" id="themeDark" onclick="setTheme('dark')" aria-pressed="false">🌙 Ciemny</button><button type="button" id="themeSystem" onclick="setTheme('system')" aria-pressed="false">⚙️ Systemowy</button></div></div><div class="small-note" id="mapLabelSummary">Etykiety: —</div><div class="small-note" id="dataStatus">Połączenie z danymi: oczekiwanie…</div><div class="small-note" id="lastUpdateSettings">Ostatnia aktualizacja: —</div><div class="small-note" id="vehicleCountSettings">Widoczne pojazdy: —</div></div>
</section>
<section id="baza">
 <div class="section-head"><div><h2 id="fleetDatabaseTitle">Baza pojazdów ZTM</h2><div class="hint" id="fleetDatabaseHint">Katalog pojazdów na podstawie danych źródłowych ZTM Gdańsk</div></div></div>
 <div class="surface">
  <div id="gdyniaFleetEditor" style="display:none;border:1px solid var(--line);border-radius:14px;padding:14px;margin-bottom:14px">
   <b>Dodaj pojazd do bazy ZKM Gdynia</b>
   <form onsubmit="addGdyniaFleetVehicle(event)" style="display:grid;grid-template-columns:repeat(auto-fit,minmax(150px,1fr));gap:9px;margin-top:10px">
    <input id="gdFleetCode" required maxlength="24" placeholder="Numer taborowy *">
    <input id="gdFleetBrand" maxlength="60" placeholder="Marka">
    <input id="gdFleetModel" maxlength="100" placeholder="Model">
    <input id="gdFleetCarrier" maxlength="100" placeholder="Przewoźnik">
    <select id="gdFleetType"><option value="">Typ pojazdu</option><option>Autobus</option><option>Trolejbus</option><option>Tramwaj</option></select>
    <input id="gdFleetYear" maxlength="4" inputmode="numeric" placeholder="Rok produkcji">
    <input id="gdFleetNotes" maxlength="300" placeholder="Uwagi">
    <button class="primary" type="submit">Dodaj pojazd</button>
   </form>
   <div class="small-note" id="gdyniaFleetEditorStatus" aria-live="polite"></div>
  </div>
  <div class="toolbar"><input id="fleetDatabaseSearch" type="search" placeholder="Szukaj: numer taborowy, model, przewoźnik…" oninput="renderFleetDatabase()"><button class="primary" onclick="loadFleetDatabase(true)">Odśwież</button></div><div class="small-note" id="fleetDatabaseStatus">Pobieranie bazy pojazdów…</div><div id="fleetDatabaseTable"></div>
 </div>
</section>
<section id="konto">
 <div class="section-head"><div><h2>Konto użytkownika</h2><div class="hint">Konto Transportie — bez adresu e-mail</div></div></div>
 <div class="surface" style="max-width:520px">
  <div id="authStatus" class="small-note">Sprawdzanie konfiguracji konta…</div>
  <div id="authForms"><label class="small-note" for="authUsername">Nazwa użytkownika</label><input id="authUsername" type="text" autocomplete="username" autocapitalize="none" placeholder="np. pasjonat_ztm" maxlength="24" style="width:100%;margin:6px 0 12px"><label class="small-note" for="authPassword">Hasło</label><input id="authPassword" type="password" autocomplete="current-password" placeholder="Minimum 8 znaków" style="width:100%;margin:6px 0 12px"><div class="toolbar"><button class="primary" onclick="loginUser()">Zaloguj się</button><button class="secondary" onclick="registerUser()">Utwórz konto</button></div><p class="small-note">Nazwa: 3–24 znaki, litery bez polskich znaków, cyfry, kropka lub podkreślenie. Hasło: minimum 8 znaków. Nie ma odzyskiwania hasła przez e-mail.</p></div>
  <div id="accountPanel" style="display:none"><b id="accountUsername"></b><p class="small-note">Jesteś zalogowany/a. Możesz przesyłać zdjęcia pojazdów — publikacja nastąpi po akceptacji administratora.</p><div class="gallery-upload-form"><h3>Dodaj zdjęcie pojazdu</h3><form onsubmit="uploadVehiclePhoto(event)"><label class="small-note" for="galleryCity">Miasto</label><select id="galleryCity" required><option value="gdansk">Gdańsk</option><option value="gdynia">Gdynia</option></select><label class="small-note" for="galleryVehicleCode">Numer taborowy</label><input id="galleryVehicleCode" required maxlength="24" placeholder="np. 1032"><label class="small-note" for="galleryPhotoFile">Zdjęcie (JPG, PNG lub WebP; maks. 8 MB)</label><input id="galleryPhotoFile" type="file" accept="image/jpeg,image/png,image/webp" required><label class="small-note" for="galleryPhotoCaption">Opis (opcjonalnie)</label><input id="galleryPhotoCaption" maxlength="240" placeholder="Autor, miejsce, data…"><button class="primary" type="submit">Prześlij do akceptacji</button></form><div id="galleryUploadStatus" class="small-note" aria-live="polite"></div></div><button class="secondary" onclick="logoutUser()">Wyloguj</button></div>
 </div>
</section>
<section id="administracja">
 <div class="section-head"><div><h2>Panel administracyjny</h2><div class="hint">Zarządzanie użytkownikami i rangami Transportie</div></div><button class="secondary" onclick="loadAdminUsers()">Odśwież listę</button></div>
 <div class="surface"><div id="adminStatus" class="small-note">Zarządzanie użytkownikami jest dostępne dla właściciela; galerią zarządzają administratorzy.</div><div id="adminUsers"></div><div class="admin-gallery-section"><h3>Zdjęcia oczekujące na akceptację</h3><div id="adminGalleryStatus" class="small-note">Pobieranie kolejki zdjęć…</div><div id="adminGalleryQueue"></div></div><div class="admin-gallery-section"><h3>Opublikowane zdjęcia</h3><div id="adminPublishedGalleryStatus" class="small-note">Lista zdjęć zatwierdzonych.</div><button type="button" class="secondary" onclick="loadPublishedGallery()">Pokaż opublikowane zdjęcia</button><div id="adminPublishedGallery"></div></div></div>
</section>
</main>
<div id="appError" style="display:none;position:fixed;z-index:99999;left:10px;right:10px;bottom:10px;background:#fff0f0;color:#8b1e1e;border:1px solid #e6aaaa;border-radius:12px;padding:12px;font:13px/1.4 system-ui;max-height:35vh;overflow:auto"><b>Błąd aplikacji</b><div id="appErrorText"></div></div>
<script>
(function(){
 function report(message){
  const box=document.getElementById('appError');
  const out=document.getElementById('appErrorText');
  if(box&&out){box.style.display='block';out.textContent=String(message||'Nieznany błąd');}
 }
 window.addEventListener('error',function(e){const message=String(e.message||'');if(message==='Script error.'||message==='Script error'){console.warn('Safari zgłosił ogólny błąd skryptu bez dostępnych szczegółów; pomijam fałszywy komunikat.');return;}report(message||'Błąd JavaScript');});
 window.addEventListener('unhandledrejection',function(e){report('Promise: '+(e.reason&&e.reason.message||e.reason||'błąd'));});
})();
</script>
<script>
let map=null;let allStops=[];let stopRenderer=null;let vehiclesUpdateInFlight=false;let mapDarkTiles=null;let mapLightTiles=null;let darkMapMode=true;let stopsVisible=true;let stopsLoading=false;const STOP_MARKERS_MIN_ZOOM=15;
function initMap(){
 try{
  if(!window.L||map)return;
  map=L.map('map',{zoomControl:false,attributionControl:false,preferCanvas:true}).setView(window.transportieCity==='gdynia'?[54.518,18.538]:[54.3520,18.6466],12);if(!map.getPane('stopsPane')){map.createPane('stopsPane');map.getPane('stopsPane').classList.add('leaflet-stop-pane');map.getPane('stopsPane').style.zIndex='680';map.getPane('stopsPane').style.pointerEvents='none';}L.control.attribution({prefix:'🇵🇱'}).addTo(map);map.whenReady(()=>{if(typeof loadStops==='function')loadStops();});map.on('zoomend',()=>{updateStopMarkerVisibility();refreshTooltips();});map.on('moveend',refreshTooltips);map.on('click',function(event){if(!map)return;const tap=map.latLngToContainerPoint(event.latlng);let nearestId=null,nearest=null,nearestDistance=34;Object.entries(stopMarkers).forEach(([id,marker])=>{if(!map.hasLayer(marker))return;const point=map.latLngToContainerPoint(marker.getLatLng()),distance=point.distanceTo(tap);if(distance<nearestDistance){nearestDistance=distance;nearest=marker;nearestId=id;}});if(nearest&&nearestId){const stop=allStops.find(item=>String(item.stopId??item.stop_id??item.id??'')===String(nearestId));showStopDepartures(nearestId,stop?.stopName||stop?.stopDesc||'Przystanek');}});stopRenderer=L.svg({padding:0.5});
  mapDarkTiles=L.tileLayer('https://{s}.tile.openstreetmap.org/{z}/{x}/{y}.png',{attribution:'© OpenStreetMap contributors',subdomains:'abc',maxZoom:19,className:'transportie-dark-tiles'}).addTo(map);
  mapLightTiles=L.tileLayer('https://{s}.tile.openstreetmap.org/{z}/{x}/{y}.png',{attribution:'© OpenStreetMap contributors',subdomains:'abc',maxZoom:19});
 }catch(e){console.error('Map init:',e);}
}
function loadMapLibrary(){
 if(window.L){initMap();if(typeof updateVehicles==='function')updateVehicles();if(typeof loadStops==='function')loadStops();return;}
 const script=document.createElement('script');
 script.src='https://unpkg.com/leaflet@1.9.4/dist/leaflet.js';
 script.crossOrigin='anonymous';
 script.async=true;
 script.onload=()=>{initMap();if(typeof updateVehicles==='function')updateVehicles();if(typeof loadStops==='function')loadStops();};
 script.onerror=()=>{
  console.error('Nie udało się pobrać biblioteki Leaflet.');
  const box=document.getElementById('appError');
  const out=document.getElementById('appErrorText');
  if(box&&out){box.style.display='block';out.textContent='Nie udało się załadować mapy (Leaflet). Sprawdź połączenie z internetem i odśwież stronę.';}
 };
 document.head.appendChild(script);
}

window.transportieCity = (localStorage.getItem('transportie-city') === 'gdynia') ? 'gdynia' : 'gdansk';
const __transportieFetch = window.fetch.bind(window);
window.fetch = function(input, init){
 let url = typeof input === 'string' ? input : (input && input.url);
 if(typeof url === 'string' && url.startsWith('/api/') && !url.startsWith('/api/auth/')){
  const parsed = new URL(url, window.location.origin);
  parsed.searchParams.set('city', window.transportieCity);
  input = parsed.pathname + parsed.search + parsed.hash;
 }
 return __transportieFetch(input, init);
};
window.changeTransportieCity = function(city){
 if(!['gdansk','gdynia'].includes(city) || city === window.transportieCity)return;
 window.transportieCity = city;
 try{localStorage.setItem('transportie-city',city);}catch(e){}
 const gdynia = city === 'gdynia';
 const subtitle = gdynia ? 'Gdynia · komunikacja miejska' : 'Gdańsk · tracker komunikacji miejskiej';
 document.querySelectorAll('header .subtitle').forEach(el=>el.textContent=subtitle);
 const navSmall=document.querySelector('.nav-brand small');if(navSmall)navSmall.textContent=gdynia?'Gdynia · komunikacja miejska':'Gdańsk · komunikacja miejska';
 document.title = gdynia ? 'Transportie – komunikacja miejska Gdyni' : 'Transportie – mapa komunikacji miejskiej Gdańska';
 allStops=[];vehicles=[];scheduleRoutes=[];
 if(typeof selectedVehicleHistoryLine!=='undefined')selectedVehicleHistoryLine=null;
 if(typeof vehicleRouteDataCache!=='undefined')vehicleRouteDataCache.clear();
 Object.keys(markers).forEach(id=>{if(map&&markers[id])map.removeLayer(markers[id]);delete markers[id];});
 Object.keys(stopMarkers).forEach(id=>{if(map&&stopMarkers[id])map.removeLayer(stopMarkers[id]);delete stopMarkers[id];});
 if(map)map.setView(gdynia?[54.518,18.538]:[54.3520,18.6466],12);
 const picker=document.getElementById('transportieCity');if(picker)picker.value=city;
 const connection=document.getElementById('connection');if(connection)connection.textContent='Łączenie z GPS';
 if(typeof setGpsConnectionStatus==='function')setGpsConnectionStatus('connecting');
 if(typeof loadStops==='function'){if(stopsLoading)window.__stopsReloadPending=true;else loadStops();}
 if(typeof updateVehicles==='function'){if(vehiclesUpdateInFlight)window.__vehiclesReloadPending=true;else updateVehicles();}
 if(typeof loadScheduleRoutes==='function')loadScheduleRoutes(true);
 if(typeof loadDepartedSessions==='function'&&document.getElementById('wyjechalo')?.classList.contains('active'))loadDepartedSessions(true);
 if(typeof loadVehicleLines==='function'&&document.getElementById('linia')?.classList.contains('active'))loadVehicleLines(true);
 if(typeof loadAnnouncements==='function'&&document.getElementById('komunikaty')?.classList.contains('active'))loadAnnouncements();
 if(typeof loadFleetDatabase==='function'&&document.getElementById('baza')?.classList.contains('active'))loadFleetDatabase(true);
 const fleetNavButton=document.getElementById('fleetDatabaseNavButton');if(fleetNavButton)fleetNavButton.textContent=gdynia?'🚍 Baza pojazdów ZKM Gdynia':'🚍 Baza pojazdów ZTM Gdańsk';
 const fleetTitle=document.getElementById('fleetDatabaseTitle');if(fleetTitle)fleetTitle.textContent=gdynia?'Baza pojazdów ZKM Gdynia':'Baza pojazdów ZTM Gdańsk';
 const fleetEditor=document.getElementById('gdyniaFleetEditor');if(fleetEditor)fleetEditor.style.display=gdynia?'block':'none';
};

const markers={};let stopMarkers={};let vehicles=[];let userLocationMarker=null;
const cityPicker=document.getElementById('transportieCity');if(cityPicker)cityPicker.value=window.transportieCity;
if(window.transportieCity==='gdynia'){
 const initialSubtitle='Gdynia · komunikacja miejska';
 document.querySelectorAll('header .subtitle').forEach(el=>el.textContent=initialSubtitle);
 const initialNavSmall=document.querySelector('.nav-brand small');if(initialNavSmall)initialNavSmall.textContent=initialSubtitle;
 document.title='Transportie – komunikacja miejska Gdyni';
 const fleetNavButton=document.getElementById('fleetDatabaseNavButton');if(fleetNavButton)fleetNavButton.textContent='🚍 Baza pojazdów ZKM Gdynia';
 const fleetTitle=document.getElementById('fleetDatabaseTitle');if(fleetTitle)fleetTitle.textContent='Baza pojazdów ZKM Gdynia';
 const fleetHint=document.getElementById('fleetDatabaseHint');if(fleetHint)fleetHint.textContent='Własna baza taboru ZKM Gdynia · dodawanie dla moderatorów i administratorów';
 const fleetEditor=document.getElementById('gdyniaFleetEditor');if(fleetEditor)fleetEditor.style.display='block';
}
loadMapLibrary();
let labelSettings={line:true,brigade:true,fleet:true};
try{const saved=JSON.parse(localStorage.getItem('transportie-labels')||'null');if(saved)labelSettings={...labelSettings,...saved};}catch(e){}
document.getElementById('showLine').checked=labelSettings.line;
document.getElementById('showBrigade').checked=labelSettings.brigade;
document.getElementById('showFleet').checked=labelSettings.fleet;
function getThemePreference(){try{const saved=localStorage.getItem('transportie-theme');return ['light','dark','system'].includes(saved)?saved:'system';}catch(e){return 'system';}}
function applyTheme(){const pref=getThemePreference(),dark=pref==='dark'||(pref==='system'&&window.matchMedia&&window.matchMedia('(prefers-color-scheme: dark)').matches);document.documentElement.dataset.theme=dark?'dark':'light';['light','dark','system'].forEach(name=>{const el=document.getElementById('theme'+name.charAt(0).toUpperCase()+name.slice(1));if(el){el.setAttribute('aria-pressed',String(pref===name));el.classList.toggle('selected',pref===name);}});}
function setTheme(theme){if(!['light','dark','system'].includes(theme))return;try{localStorage.setItem('transportie-theme',theme);}catch(e){}applyTheme();}
if(window.matchMedia){const themeMedia=window.matchMedia('(prefers-color-scheme: dark)');if(themeMedia.addEventListener)themeMedia.addEventListener('change',()=>{if(getThemePreference()==='system')applyTheme();});}
applyTheme();
let fleetDatabaseRows=[];
let gdyniaFleetCanEdit=false;
async function loadFleetDatabase(force){
 const status=document.getElementById('fleetDatabaseStatus'),box=document.getElementById('fleetDatabaseTable');
 if(!status||!box)return;
 const gdynia=window.transportieCity==='gdynia';
 document.getElementById('fleetDatabaseTitle').textContent=gdynia?'Baza pojazdów ZKM Gdynia':'Baza pojazdów ZTM Gdańsk';
 document.getElementById('fleetDatabaseHint').textContent=gdynia?'Własna baza taboru ZKM Gdynia · dodawanie dla moderatorów i administratorów':'Katalog pojazdów na podstawie danych źródłowych ZTM Gdańsk';
 const navButton=document.getElementById('fleetDatabaseNavButton');if(navButton)navButton.textContent=gdynia?'🚍 Baza pojazdów ZKM Gdynia':'🚍 Baza pojazdów ZTM Gdańsk';
 const editor=document.getElementById('gdyniaFleetEditor');
 if(editor)editor.style.display=gdynia?'block':'none';
 status.textContent=gdynia?'Pobieranie bazy ZKM Gdynia…':'Pobieranie oficjalnej bazy pojazdów ZTM…';
 if(force)box.innerHTML='';
 try{
  if(gdynia){
   const session=getSession();
   const access=await authRequest('/api/fleet/gdynia/access',null,session?.access_token);
   gdyniaFleetCanEdit=!!access.can_edit;
   if(editor){editor.style.display='block';const accessNote=document.getElementById('gdyniaFleetEditorStatus');if(accessNote)accessNote.textContent=gdyniaFleetCanEdit?'Możesz dodawać pojazdy do bazy ZKM Gdynia.':'Dodawanie jest dostępne po zalogowaniu na konto moderatora lub administratora.';}
  }
  const response=await fetch(gdynia?'/api/fleet/gdynia':'/api/fleet',{cache:'no-store'});
  const data=await response.json();
  if(!response.ok||data.error)throw new Error(data.error||'Błąd pobierania bazy');
  fleetDatabaseRows=Array.isArray(data.vehicles)?data.vehicles:[];
  status.textContent='Pojazdy w bazie: '+fleetDatabaseRows.length+' · Źródło: '+(data.source||(gdynia?'ZKM Gdynia':'ZTM Gdańsk'))+(data.lastUpdate?' · Aktualizacja: '+data.lastUpdate:'');
  renderFleetDatabase();
 }catch(error){status.textContent='Nie udało się pobrać bazy pojazdów: '+error.message;box.innerHTML='<div class="empty">Baza jest chwilowo niedostępna. Spróbuj ponownie później.</div>';}
}
async function addGdyniaFleetVehicle(event){
 event.preventDefault();
 const session=getSession(),status=document.getElementById('gdyniaFleetEditorStatus');
 if(!session?.access_token){status.textContent='Zaloguj się, aby dodać pojazd.';return;}
 const payload={vehicleCode:document.getElementById('gdFleetCode').value.trim(),brand:document.getElementById('gdFleetBrand').value,model:document.getElementById('gdFleetModel').value,carrier:document.getElementById('gdFleetCarrier').value,vehicleType:document.getElementById('gdFleetType').value,productionYear:document.getElementById('gdFleetYear').value,notes:document.getElementById('gdFleetNotes').value};
 const button=event.submitter;if(button)button.disabled=true;
 try{await authRequest('/api/fleet/gdynia',payload,session.access_token);status.textContent='Pojazd zapisany w bazie ZKM Gdynia.';event.target.reset();await loadFleetDatabase(true);}
 catch(error){status.textContent=error.message;}
 finally{if(button)button.disabled=false;}
}
function renderFleetDatabase(){const box=document.getElementById('fleetDatabaseTable');if(!box)return;const q=(document.getElementById('fleetDatabaseSearch')?.value||'').trim().toLowerCase();const rows=fleetDatabaseRows.filter(v=>Object.values(v).some(x=>x!=null&&String(x).toLowerCase().includes(q)));if(!rows.length){box.innerHTML='<div class="empty">Brak pojazdów pasujących do wyszukiwania.</div>';return;}const val=(v,keys)=>{for(const k of keys){if(v[k]!=null&&String(v[k]).trim()!=='')return String(v[k]);}return '—';};box.innerHTML='<div class="table-wrap"><table><thead><tr><th>Nr taborowy</th><th>Marka / model</th><th>Przewoźnik</th><th>Typ</th><th>Rok</th></tr></thead><tbody>'+rows.map(v=>'<tr><td><b>#'+safe(val(v,['vehicleCode','fleetNumber','fleet','number']))+'</b></td><td>'+safe([val(v,['brand','make','manufacturer']),val(v,['model','vehicleModel'])].filter(x=>x!=='—').join(' ')||'—')+'</td><td>'+safe(val(v,['carrier','carrirer','operator']))+'</td><td>'+safe(val(v,['vehicleType','type','category']))+'</td><td>'+safe(val(v,['productionYear','year','manufactureYear']))+'</td></tr>').join('')+'</tbody></table></div>';}const panelHistory=[];
function showSection(id,button,fromHistory=false){const currentPanel=document.querySelector('main section.active');if(!fromHistory&&currentPanel&&currentPanel.id!==id){panelHistory.push(currentPanel.id);if(panelHistory.length>30)panelHistory.shift();}document.body.classList.toggle('map-controls-hidden',id!=='mapa');document.querySelectorAll('main section').forEach(s=>s.classList.remove('active'));document.querySelectorAll('nav button').forEach(b=>b.classList.remove('active'));document.getElementById(id).classList.add('active');document.body.classList.toggle('panel-open',id!=='mapa');if(typeof syncPanelBack==='function')syncPanelBack();if(button)button.classList.add('active');if(window.innerWidth<=850){document.body.classList.add('menu-closed');document.body.classList.remove('mobile-menu-open');document.querySelectorAll('#bottomNav button').forEach(b=>b.classList.toggle('active',b.getAttribute('onclick')&&b.getAttribute('onclick').includes("'"+id+"'")));}if(id==='mapa'&&map)setTimeout(()=>map.invalidateSize(),180);if(id==='ulubione')renderFavorites();if(id==='wyjechalo')loadDepartedSessions(true);if(id==='komunikaty')loadAnnouncements();if(id==='baza')loadFleetDatabase(false);if(id==='konto')refreshAccount();if(id==='rozklady'){const picker=document.getElementById('scheduleDate');if(picker&&!picker.value)picker.value=new Date().toLocaleDateString('en-CA',{timeZone:'Europe/Warsaw'});loadScheduleAlerts();loadScheduleRoutes();}if(id==='linia'){loadVehicleLines();}if(id==='odjazdy'){if(!allStops.length)loadStops();}}
 window.showSection=showSection;
function goBackPanel(){const target=panelHistory.pop()||'mapa';showSection(target,null,true);}
window.goBackPanel=goBackPanel;
 function syncPanelBack(){const active=document.querySelector('main section.active');const visible=!!active&&active.id!=='mapa';document.body.classList.toggle('panel-open',visible);const back=document.getElementById('panelBack');if(back){back.style.display=visible?'grid':'none';back.style.visibility=visible?'visible':'hidden';back.style.pointerEvents=visible?'auto':'none';}}
 window.syncPanelBack=syncPanelBack;
 if(!window.__panelBackObserver){const main=document.querySelector('main');if(main){window.__panelBackObserver=new MutationObserver(syncPanelBack);window.__panelBackObserver.observe(main,{subtree:true,childList:true,attributes:true,attributeFilter:['class']});}}
 document.addEventListener('DOMContentLoaded',syncPanelBack);setTimeout(syncPanelBack,0);
function toggleMenu(){if(window.innerWidth<=850){document.body.classList.toggle('mobile-menu-open');}else{document.body.classList.toggle('menu-closed');}if(map)setTimeout(()=>map.invalidateSize(),260);}
function showBottomSection(id,button){showSection(id,button);document.querySelectorAll('#bottomNav button').forEach(b=>b.classList.toggle('active',b===button));}
function updateStopMarkerVisibility(){if(!map)return;const shouldShow=stopsVisible&&map.getZoom()>=STOP_MARKERS_MIN_ZOOM;Object.values(stopMarkers).forEach(marker=>{const visible=map.hasLayer(marker);if(shouldShow&&!visible)marker.addTo(map);else if(!shouldShow&&visible)map.removeLayer(marker);});}
function toggleStopVisibility(){stopsVisible=!stopsVisible;updateStopMarkerVisibility();const b=document.querySelector('#mapTools button:first-child');if(b)b.classList.toggle('tool-off',!stopsVisible);}
function toggleMapLayer(){if(!map||!mapDarkTiles||!mapLightTiles)return;if(darkMapMode){map.removeLayer(mapDarkTiles);mapLightTiles.addTo(map);}else{map.removeLayer(mapLightTiles);mapDarkTiles.addTo(map);}darkMapMode=!darkMapMode;const b=document.querySelector('#mapTools button:nth-child(2)');if(b)b.classList.toggle('tool-off',!darkMapMode);}
function zoomMap(delta){if(map)map.setZoom(map.getZoom()+delta);}
window.zoomMap=zoomMap;
function locateUser(){const button=document.getElementById('myLocation');button.disabled=true;if(!navigator.geolocation){button.disabled=false;return;}navigator.geolocation.getCurrentPosition(pos=>{const lat=pos.coords.latitude,lon=pos.coords.longitude;if(map){map.closePopup();if(userLocationMarker){userLocationMarker.unbindPopup();userLocationMarker.unbindTooltip();map.removeLayer(userLocationMarker);}userLocationMarker=L.circleMarker([lat,lon],{radius:10,color:'#fff',weight:4,fillColor:'#1765d1',fillOpacity:1}).addTo(map);userLocationMarker.unbindPopup();userLocationMarker.unbindTooltip();map.setView([lat,lon],16);map.closePopup();}button.disabled=false;},()=>{button.disabled=false;},{enableHighAccuracy:true,timeout:15000,maximumAge:30000});}
function saveLabelSettings(){labelSettings={line:document.getElementById('showLine').checked,brigade:document.getElementById('showBrigade').checked,fleet:document.getElementById('showFleet').checked};localStorage.setItem('transportie-labels',JSON.stringify(labelSettings));const summary=document.getElementById('mapLabelSummary');if(summary)summary.textContent='Etykiety: '+([labelSettings.line?'Linia':null,labelSettings.brigade?'Brygada':null,labelSettings.fleet?'Tabor':null].filter(Boolean).join(' · ')||'wyłączone');refreshTooltips();}
async function loadStops(){
 if(stopsLoading){window.__stopsReloadPending=true;return;}
 if(!map||!window.L)return;
 const requestedCity=window.transportieCity;
 stopsLoading=true;
 try{
  const response=await fetch('/api/stops',{cache:'no-store'});
  const data=await response.json().catch(()=>({}));
  if(requestedCity!==window.transportieCity)return;
  if(!response.ok)throw new Error(data.error||'Nie udało się pobrać przystanków: HTTP '+response.status);
  allStops=Array.isArray(data.stops)?data.stops:[];
  console.info('[Przystanki] pobrano:',allStops.length,'źródło:',data.source||'ZTM');
  if(!allStops.length)throw new Error(data.error||'API zwróciło pustą listę przystanków');
  let created=0;
  allStops.forEach(stop=>{
   const id=String(stop.stopId??stop.stop_id??stop.id??'').trim();
   const lat=Number(stop.lat??stop.stopLat??stop.stop_lat??stop.latitude);
   const lon=Number(stop.lon??stop.stopLon??stop.stop_lon??stop.longitude);
   const name=stop.stopName||stop.stopDesc||stop.stop_name||stop.name||'Przystanek';
   const platform=String(stop.subName||stop.sub_name||stop.stopCode||stop.stop_code||stop.platform||'').trim();
   if(!id||!Number.isFinite(lat)||!Number.isFinite(lon)||lat<53.8||lat>54.8||lon<18||lon>19.2||stopMarkers[id])return;
   const platformLabel=/^\d+$/.test(platform)?platform.padStart(2,'0'):platform;
   const iconHtml='<span class="stop-icon" aria-label="Przystanek"><svg class="stop-sign" viewBox="0 0 24 24" aria-hidden="true" focusable="false"><path d="M5 5.5A2.5 2.5 0 0 1 7.5 3h9A2.5 2.5 0 0 1 19 5.5V17H5z" fill="none" stroke="currentColor" stroke-width="2" stroke-linejoin="round"/><path d="M7.5 6h9v6h-9z" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linejoin="round"/><path d="M7 17v2m10-2v2M3.5 9H5m14 0h1.5" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round"/><circle cx="8" cy="15" r="1" fill="currentColor"/><circle cx="16" cy="15" r="1" fill="currentColor"/></svg></span>';
   const marker=L.marker([lat,lon],{
    pane:'stopsPane',zIndexOffset:10000,keyboard:true,interactive:true,bubblingMouseEvents:false,riseOnHover:true,
    icon:L.divIcon({className:'stop-marker',html:iconHtml,iconSize:[36,36],iconAnchor:[18,18]})
   });
   marker.on('click',event=>{if(event&&event.originalEvent&&window.L)window.L.DomEvent.stopPropagation(event.originalEvent);showStopDepartures(id,name);});
   stopMarkers[id]=marker;
   created++;
  });
  if(!created&&!Object.keys(stopMarkers).length)throw new Error('Dane przystanków pobrano, ale nie utworzono żadnego znacznika. Sprawdź współrzędne w API.');
  updateStopMarkerVisibility();
  refreshTooltips();
  console.info('[Przystanki] utworzono klikalne ikony:',created,'łącznie:',Object.keys(stopMarkers).length);
 }catch(e){
  console.error('[Przystanki] błąd:',e);
  const results=document.getElementById('stopSearchResults');
  if(results)results.innerHTML='<div class="empty">Nie udało się pobrać przystanków ZTM: '+safe(e.message)+'</div>';
 }finally{stopsLoading=false;if(window.__stopsReloadPending){window.__stopsReloadPending=false;loadStops();}}
}
function parseStopTime(value){if(!value)return null;const raw=String(value).trim();let date=new Date(raw);if(!isNaN(date.getTime()))return date;const match=raw.match(/(?:T|^)(\d{1,2}):(\d{2})(?::(\d{2}))?/);if(match){date=new Date();date.setHours(Number(match[1]),Number(match[2]),Number(match[3]||0),0);if(date.getTime()<Date.now()-60000)date.setDate(date.getDate()+1);return date;}return null;}
function stopDepartureMarkup(d){const rawTime=d.estimatedTime||d.estimated_time||d.estimatedDepartureTime||d.estimated_departure_time||d.expectedTime||d.plannedDepartureTime||d.planned_departure_time||d.departureTime||d.departure_time||d.arrivalTime||d.arrival_time||d.time||d.theoreticalTime||d.theoretical_time||d.theoreticalDepartureTime||d.theoretical_departure_time||d.scheduledTime||d.scheduled_time;const dt=parseStopTime(rawTime);const t=dt?dt.toLocaleTimeString('pl-PL',{hour:'2-digit',minute:'2-digit'}):(rawTime?String(rawTime).match(/\\d{1,2}:\\d{2}/)?.[0]||'—':'—');const wait=dt?Math.max(0,Math.round((dt.getTime()-Date.now())/60000)):null;const delay=d.delayInSeconds??d.delay_in_seconds;const mins=wait!==null?(wait===0?'teraz':'za '+wait+' min'):(delay==null?'':(delay>0?'+':'')+Math.round(delay/60)+' min');const line=d.routeShortName||d.route||d.routeId||d.route_id||'—';const direction=d.headsign||d.direction||d.destination||'kierunek nieznany';const fleet=d.vehicleCode??d.vehicleId??d.vehicleNumber??d.fleetNumber;const clickable=fleet!=null&&fleet!=='';return '<div class="departure-row'+(clickable?' departure-row-clickable':'')+'"'+(clickable?' role="button" tabindex="0" data-departure-vehicle="'+safe(fleet)+'" aria-label="Pokaż pojazd '+safe(fleet)+' na mapie"':'')+'><span><b>'+safe(line)+'</b> · '+safe(direction)+(clickable?'<span class="departure-fleet" aria-hidden="true">#'+safe(fleet)+'</span>':'<small class="small-note">pojazd niepodany w danych</small>')+'</span><span><b>'+safe(mins||'—')+'</b><br><small>'+safe(t)+'</small></span></div>';}
function stopDepartureBoardMarkup(d){
 const rawActual=d.estimatedTime||d.estimated_time||d.estimatedDepartureTime||d.estimated_departure_time||d.expectedTime||d.plannedDepartureTime||d.planned_departure_time||d.departureTime||d.departure_time||d.arrivalTime||d.arrival_time||d.time||d.theoreticalTime||d.theoretical_time||d.scheduledTime||d.scheduled_time;
 const rawPlan=d.theoreticalTime||d.theoretical_time||d.theoreticalDepartureTime||d.theoretical_departure_time||d.scheduledTime||d.scheduled_time||d.plannedTime||d.planned_time||'';
 const actual=parseStopTime(rawActual),planned=parseStopTime(rawPlan);
 const fmt=value=>value?value.toLocaleTimeString('pl-PL',{hour:'2-digit',minute:'2-digit'}):'—';
 const wait=actual?Math.max(0,Math.round((actual.getTime()-Date.now())/60000)):null;
 const waitText=wait===null?'—':wait<60?wait+' min':Math.floor(wait/60)+' h '+(wait%60)+' min';
 const delay=actual&&planned?Math.round((actual.getTime()-planned.getTime())/60000):Number(d.delayInSeconds??d.delay_in_seconds??0)/60;
 const delayed=Number.isFinite(delay)&&delay>=2;
 const line=d.routeShortName||d.route||d.routeId||d.route_id||'—';
 const direction=d.headsign||d.direction||d.destination||'Kierunek nieznany';
 const fleet=d.vehicleCode??d.vehicleId??d.vehicleNumber??d.fleetNumber;
 const live=fleet!==undefined&&fleet!==null&&String(fleet)!=='';
 const tram=/tram|streetcar/i.test(String(d.transportType||d.transport_type||d.vehicleType||d.vehicle_type||d.routeType||''));
 const transportIcon=tram?'<path d="M8 3h16v18H8zM11 7h10M11 11h10M12 25l-3 4m11-4 3 4M12 21v3m8-3v3" />':'<path d="M8 3h16a4 4 0 0 1 4 4v18H4V7a4 4 0 0 1 4-4Zm0 4v10h16V7H8Zm2 13a2 2 0 1 0 0 4 2 2 0 0 0 0-4Zm12 0a2 2 0 1 0 0 4 2 2 0 0 0 0-4Z"/>';
 const accessible=[];
 if(d.airConditioning===true||d.air_conditioning===true)accessible.push('<span title="Klimatyzacja">❄</span>');
 if(d.wheelchairAccessible===true||d.wheelchair_accessible===true||d.wheelchair===true)accessible.push('<span title="Dostęp dla wózków">♿</span>');
 if(d.bikeAllowed===true||d.bike_allowed===true)accessible.push('<span title="Możliwość przewozu roweru">🚲</span>');
 if(d.lowFloor===true||d.low_floor===true)accessible.push('<span title="Niska podłoga">♿</span>');
 const planLabel=delayed&&planned?'<s>'+fmt(planned)+'</s>':'';
 const rightTime=delayed&&actual?'<span class="stop-board-actual">'+fmt(actual)+'</span>':'<span class="stop-board-time">'+fmt(actual||planned)+'</span>';
 const mapAction=live?'<button type="button" class="stop-board-map" data-departure-vehicle="'+safe(fleet)+'"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="m3 6 6-3 6 3 6-3v15l-6 3-6-3-6 3V6Zm6-3v15m6-12v15" fill="none" stroke="currentColor" stroke-width="2" stroke-linejoin="round"/></svg>Kurs na mapie</button>':'<span class="stop-board-no-gps">Brak pozycji GPS</span>';
 return '<article class="stop-board-item'+(live?' is-live':'')+'"><div class="stop-board-live-icon" aria-label="'+(live?'Dane pojazdu dostępne':'Brak danych GPS')+'">'+(live?'◔':'⌁̸')+'</div><div class="stop-board-main"><div class="stop-board-line"><svg viewBox="0 0 32 32" aria-hidden="true">'+transportIcon+'</svg><b>'+safe(line)+'</b></div><div class="stop-board-direction">'+safe(direction)+'</div><div class="stop-board-bottom">'+(live&&accessible.length?'<div class="stop-board-access">'+accessible.join('')+'</div>':mapAction)+'</div></div><div class="stop-board-right"><b class="stop-board-countdown">'+safe(waitText)+'</b><div class="stop-board-clock">'+planLabel+rightTime+(live?'<span class="stop-board-fleet">#'+safe(fleet)+'</span>':'')+'</div>'+(live&&accessible.length?mapAction:'')+'</div></article>';
}
async function loadStopDepartures(id,marker,name){try{const response=await fetch('/api/departures/'+encodeURIComponent(id)+'?city='+encodeURIComponent(window.transportieCity||'gdansk'),{cache:'no-store'});const data=await response.json();if(!response.ok)throw new Error(data.error||'API odjazdów');const rows=Array.isArray(data.departures)?data.departures:[];const html=rows.length?rows.slice(0,15).map(stopDepartureMarkup).join(''):'<div class="empty">Brak najbliższych odjazdów w aktualnym źródle ZTM.</div>';marker.setPopupContent('<div class="stop-popup"><b>'+safe(name||'Przystanek')+'</b><div class="small-note">Linia · kierunek · tabor · czas przyjazdu</div>'+html+'</div>');}catch(e){marker.setPopupContent('<div class="stop-popup"><b>'+safe(name||'Przystanek')+'</b><div class="small-note">Nie udało się pobrać odjazdów: '+safe(e.message)+'</div></div>');}}
function selectStopCardTab(tab,button){
 const box=document.getElementById('stopDeparturesContent');if(!box)return;
 box.querySelectorAll('[data-stop-tab]').forEach(item=>item.classList.toggle('active',item===button));
 box.querySelectorAll('[data-stop-panel]').forEach(panel=>panel.classList.toggle('active',panel.getAttribute('data-stop-panel')===tab));
}
window.selectStopCardTab=selectStopCardTab;
async function loadStopSchedule(stopId,stopName){
 const box=document.getElementById('stopScheduleContent');
 if(!box)return;
 box.innerHTML='<div class="empty">Pobieranie linii i rozkładów '+(window.transportieCity==='gdynia'?'ZKM':'ZTM')+'…</div>';
 try{
  const response=await fetch('/api/stop-schedule/'+encodeURIComponent(stopId)+'?city='+encodeURIComponent(window.transportieCity||'gdansk'),{cache:'no-store'});
  const data=await response.json();
  if(!response.ok)throw new Error(data.error||'Nie udało się pobrać rozkładu przystanku.');
  const lines=Array.isArray(data.lines)?data.lines:[];
  if(!lines.length){box.innerHTML='<div class="empty">Brak kursów w dzisiejszym rozkładzie dla tego słupka.</div>';return;}
  window.stopScheduleByStop=window.stopScheduleByStop||{};
  window.stopScheduleByStop[String(stopId)]=data;
  box.innerHTML='<div class="small-note">'+safe(data.source||(window.transportieCity==='gdynia'?'Oficjalny rozkład ZKM':'Oficjalny rozkład ZTM'))+' · '+safe(data.date||'dzisiaj')+' · wybierz linię</div>'+
   '<div class="stop-line-buttons">'+lines.map(line=>'<button type="button" class="stop-line-button" data-stop-route="'+safe(line.routeId)+'"><b>'+safe(line.routeShortName||'—')+'</b><small>'+(Array.isArray(line.departures)?line.departures.length:0)+' odjazdów</small></button>').join('')+'</div>';
  box.querySelectorAll('[data-stop-route]').forEach(button=>button.addEventListener('click',()=>{
   const selected=lines.find(line=>String(line.routeId)===String(button.getAttribute('data-stop-route')));
   if(!selected)return;
   box.innerHTML='<button type="button" class="stop-schedule-back">‹ Wszystkie linie</button>'+
    '<div class="stop-line-title"><b>Linia '+safe(selected.routeShortName||'—')+'</b><small>'+safe(stopName||'Przystanek')+'</small></div>'+
    '<div class="small-note" style="margin:10px 0 6px">Godziny odjazdów · wszystkie kursy</div>'+((selected.departures||[]).slice().sort((a,b)=>String(a.time||'99:99').localeCompare(String(b.time||'99:99'))).map(item=>'<div class="schedule-stop-row" style="align-items:center;padding:11px 9px;background:rgba(255,255,255,.04);border-radius:8px;margin:5px 0"><b style="font-size:18px;min-width:58px;color:var(--blue)">'+safe(item.time||'—')+'</b><span style="flex:1"><b>'+safe(item.direction||'Kierunek nieznany')+'</b>'+(item.service?' <small>· brygada '+safe(item.service)+'</small>':'')+'</span></div>').join('')||'<div class="empty">Brak godzin dla tej linii na tym przystanku.</div>');
   box.querySelector('.stop-schedule-back').addEventListener('click',()=>loadStopScheduleFromCache(stopId,stopName));
  }));
 }catch(error){box.innerHTML='<div class="empty">Nie udało się pobrać rozkładu przystanku: '+safe(error.message)+'</div>';}
}
function loadStopScheduleFromCache(stopId,stopName){
 const box=document.getElementById('stopScheduleContent'),data=window.stopScheduleByStop&&window.stopScheduleByStop[String(stopId)];
 if(!box||!data)return;
 const lines=Array.isArray(data.lines)?data.lines:[];
 box.innerHTML='<div class="small-note">Oficjalny rozkład '+(window.transportieCity==='gdynia'?'ZKM':'ZTM')+' · '+safe(data.date||'dzisiaj')+' · wybierz linię</div>'+ 
  '<div class="stop-line-buttons">'+lines.map(line=>'<button type="button" class="stop-line-button" data-stop-route="'+safe(line.routeId)+'"><b>'+safe(line.routeShortName||'—')+'</b><small>'+(Array.isArray(line.departures)?line.departures.length:0)+' odjazdów</small></button>').join('')+'</div>';
 box.querySelectorAll('[data-stop-route]').forEach(button=>button.addEventListener('click',()=>{
  const selected=lines.find(line=>String(line.routeId)===String(button.getAttribute('data-stop-route')));
  if(!selected)return;
  box.innerHTML='<button type="button" class="stop-schedule-back">‹ Wszystkie linie</button><div class="stop-line-title"><b>Linia '+safe(selected.routeShortName||'—')+'</b><small>'+safe(stopName||'Przystanek')+'</small></div>'+
   '<div class="small-note" style="margin:10px 0 6px">Godziny odjazdów · wszystkie kursy</div>'+((selected.departures||[]).slice().sort((a,b)=>String(a.time||'99:99').localeCompare(String(b.time||'99:99'))).map(item=>'<div class="schedule-stop-row" style="align-items:center;padding:11px 9px;background:rgba(255,255,255,.04);border-radius:8px;margin:5px 0"><b style="font-size:18px;min-width:58px;color:var(--blue)">'+safe(item.time||'—')+'</b><span style="flex:1"><b>'+safe(item.direction||'Kierunek nieznany')+'</b>'+(item.service?' <small>· brygada '+safe(item.service)+'</small>':'')+'</span></div>').join('')||'<div class="empty">Brak godzin dla tej linii na tym przystanku.</div>');
  box.querySelector('.stop-schedule-back').addEventListener('click',()=>loadStopScheduleFromCache(stopId,stopName));
 }));
}
async function showStopDepartures(id,name){
 const overlay=document.getElementById('stopDeparturesOverlay'),box=document.getElementById('stopDeparturesContent');
 if(!overlay||!box)return;
 const stopName=name||'Przystanek';
 const selectedStop=(Array.isArray(allStops)?allStops:[]).find(stop=>String(stop.stopId??stop.stop_id??stop.id)===String(id));
 const stopDemandValues=selectedStop?[selectedStop.onDemand,selectedStop.isOnDemand,selectedStop.requestStop,selectedStop.request_stop,selectedStop.stopOnRequest,selectedStop.stop_on_request,selectedStop.stopType,selectedStop.stop_type,selectedStop.noteSymbol,selectedStop.noteDescription]:[];
 const stopDemandText=stopDemandValues.filter(value=>value!==undefined&&value!==null).map(value=>String(value).trim().toLowerCase()).join(' ');
 const stopIsOnDemand=stopDemandValues.some(value=>value===true||/^(1|true|yes|tak)$/i.test(String(value).trim()))||/(n\s*\/\s*[zż]|na\s+żądanie|na\s+zadanie|on[\s-]?demand)/i.test(stopDemandText);
 overlay.classList.add('open');
  if(map){setTimeout(()=>{map.invalidateSize({pan:false});},80);}overlay.setAttribute('aria-hidden','false');document.body.classList.add('stop-departures-open');
 const stopPlatform=selectedStop?(selectedStop.stopCode??selectedStop.stop_code??''):'';
 const stopDisplayName=stopName+(stopPlatform?' '+stopPlatform:'');
 const heading='<div class="stop-board-top"><div class="stop-board-name"><span class="stop-board-icon"><svg viewBox="0 0 32 32" aria-hidden="true"><path fill="currentColor" d="M8 3h16a4 4 0 0 1 4 4v18a2 2 0 0 1-2 2h-1v2h-3v-2H10v2H7v-2H6a2 2 0 0 1-2-2V7a4 4 0 0 1 4-4Zm0 4v10h16V7H8Zm2 13a2 2 0 1 0 0 4 2 2 0 0 0 0-4Zm12 0a2 2 0 1 0 0 4 2 2 0 0 0 0-4Z"/></svg></span><b>'+safe(stopDisplayName)+(stopIsOnDemand?' <small class="stop-demand-heading">(n/z)</small>':'')+'</b></div><span class="stop-board-id">ID: '+safe(id)+'</span><button type="button" class="stop-card-close" onclick="closeStopDepartures()" aria-label="Zamknij">×</button></div>';
 const tabs='<div class="stop-card-tabs"><button type="button" class="active" data-stop-tab="departures" onclick="selectStopCardTab(&quot;departures&quot;,this)">ODJAZDY</button><button type="button" data-stop-tab="schedule" onclick="selectStopCardTab(&quot;schedule&quot;,this)">ROZKŁAD</button></div>';
 box.innerHTML=heading+tabs+'<div class="stop-card-panel active" data-stop-panel="departures"><div class="empty">Pobieranie odjazdów…</div></div><div class="stop-card-panel" data-stop-panel="schedule"><div id="stopScheduleContent"><div class="empty">Pobieranie pełnego rozkładu '+(window.transportieCity==='gdynia'?'ZKM':'ZTM')+'…</div></div></div>';
 loadStopSchedule(id,stopName);
 try{
  const response=await fetch('/api/departures/'+encodeURIComponent(id)+'?city='+encodeURIComponent(window.transportieCity||'gdansk'),{cache:'no-store'});const data=await response.json();if(!response.ok)throw new Error(data.error||'API odjazdów');
  const rows=Array.isArray(data.departures)?data.departures:[];
  const now=Date.now(),limit=now+2*60*60*1000;
  const nextHour=rows.map(item=>({item,time:parseStopTime(item.estimatedTime||item.estimated_time||item.estimatedDepartureTime||item.estimated_departure_time||item.expectedTime||item.plannedDepartureTime||item.planned_departure_time||item.departureTime||item.departure_time||item.arrivalTime||item.arrival_time||item.time||item.theoreticalTime||item.theoretical_time||item.theoreticalDepartureTime||item.theoretical_departure_time||item.scheduledTime||item.scheduled_time)})).filter(entry=>entry.time&&entry.time.getTime()>=now-60000&&entry.time.getTime()<=limit).sort((a,b)=>a.time-b.time).map(entry=>entry.item);
  const html=nextHour.length?nextHour.map(stopDepartureBoardMarkup).join(''):'<div class="empty">Brak odjazdów w ciągu najbliższej godziny.</div>';
  const panel=box.querySelector('[data-stop-panel="departures"]');
  if(panel)panel.innerHTML='<div class="small-note">Linia · kierunek · numer taborowy · czas przyjazdu</div>'+html;
 }catch(e){const panel=box.querySelector('[data-stop-panel="departures"]');if(panel)panel.innerHTML='<div class="empty">Nie udało się pobrać odjazdów: '+safe(e.message)+'</div>';}
}
function closeStopDepartures(){const overlay=document.getElementById('stopDeparturesOverlay');if(overlay){overlay.classList.remove('open');overlay.setAttribute('aria-hidden','true');}document.body.classList.remove('stop-departures-open');}
window.closeStopDepartures=closeStopDepartures;
function initBottomSheetDrag(selector){
 const card=document.querySelector(selector);
 if(!card||card.dataset.dragReady==='1')return;
 card.dataset.dragReady='1';
 const isVehicle=card.classList.contains('vehicle-detail-card');
 let active=false,startY=0,startHeight=0,pointerId=null,touchId=null,startScroll=0;
 const minHeight=()=>window.innerHeight*.38;
 const maxHeight=()=>window.innerHeight*.94;
 const setHeight=next=>{
  const height=Math.max(minHeight(),Math.min(maxHeight(),next));
  card.style.setProperty('height',height+'px','important');
  card.style.setProperty('max-height','94dvh','important');
  card.style.setProperty('min-height','38dvh','important');
  if(isVehicle){const actions=document.querySelector('.vehicle-detail-actions');if(actions)actions.style.bottom=height+'px';}
 };
 const ignored=target=>!!target.closest('button,a,input,select,textarea,[contenteditable="true"],[data-no-sheet-drag],#vehicleRouteStops,.vehicle-tab-panel');
 const finish=()=>{active=false;pointerId=null;touchId=null;card.classList.remove('sheet-dragging');};
 if(isVehicle){
  // Kartę można rozszerzać uchwytem/nagłówkiem, a treść pozostaje zawsze
  // dostępna do naturalnego przewijania palcem.
  const handle=card.querySelector('.vehicle-detail-grabber')||card.querySelector('.vehicle-detail-head')||card;
  handle.style.touchAction='none';
  handle.addEventListener('pointerdown',event=>{
   if(event.pointerType==='mouse'&&event.button!==0)return;
   if(ignored(event.target))return;
   active=true;pointerId=event.pointerId;startY=event.clientY;startHeight=card.getBoundingClientRect().height;
   card.classList.add('sheet-dragging');
  });
  const moveVehicle=event=>{
   if(!active||pointerId!==event.pointerId)return;
   if(event.cancelable)event.preventDefault();
   setHeight(startHeight+startY-event.clientY);
  };
  const finishVehicle=event=>{
   if(!active||(event&&event.pointerId!==undefined&&event.pointerId!==pointerId))return;
   finish();
  };
  window.addEventListener('pointermove',moveVehicle,{passive:false});
  window.addEventListener('pointerup',finishVehicle);
  window.addEventListener('pointercancel',finishVehicle);
  return;
 }
 // Karta odjazdów jest przewijana w treści; zmiana jej wysokości działa
 // wyłącznie z małego uchwytu, nigdy z obszaru listy.
 const handle=card.querySelector('.stop-departures-grabber')||card.querySelector('.stop-card-heading')||card;
 handle.style.touchAction='none';
 let stopActive=false,stopStartY=0,stopStartHeight=0;
 handle.addEventListener('pointerdown',event=>{
  if(event.pointerType==='mouse'&&event.button!==0)return;
  if(ignored(event.target)||stopActive)return;
  stopActive=true;pointerId=event.pointerId;stopStartY=event.clientY;stopStartHeight=card.getBoundingClientRect().height;
  card.classList.add('sheet-dragging');
 });

 const stopMove=event=>{
  if(!stopActive||event.pointerId!==pointerId)return;
  if(event.cancelable)event.preventDefault();
  setHeight(stopStartHeight+stopStartY-event.clientY);
 };
 const stopFinish=event=>{if(!stopActive||(event&&event.pointerId!==undefined&&event.pointerId!==pointerId))return;stopActive=false;pointerId=null;card.classList.remove('sheet-dragging');};
 window.addEventListener('pointermove',stopMove,{passive:false});window.addEventListener('pointerup',stopFinish);window.addEventListener('pointercancel',stopFinish);
}function initStopCardResizing(){initBottomSheetDrag('.stop-departures-card');}
function initVehicleCardResizing(){initBottomSheetDrag('.vehicle-detail-card');}
initStopCardResizing();
initVehicleCardResizing();
async function authRequest(path,body,token){const headers={'Content-Type':'application/json'};if(token)headers.Authorization='Bearer '+token;let response;try{response=await fetch(path,{method:body?'POST':'GET',headers,body:body?JSON.stringify(body):undefined,cache:'no-store'});}catch(e){throw new Error('Nie udało się połączyć z serwerem kont Transportie. Sprawdź internet i spróbuj ponownie.');}const data=await response.json().catch(()=>({}));if(!response.ok)throw new Error(data.msg||data.message||data.error_description||data.error||('Serwer kont zwrócił błąd HTTP '+response.status+'.'));return data;}
function getSession(){try{return JSON.parse(localStorage.getItem('transportie-session')||'null');}catch(e){return null;}}
function showAuthMessage(msg){document.getElementById('authStatus').textContent=msg;}
function validUsername(username){return /^[a-zA-Z0-9._]{3,24}$/.test(username);}
async function refreshAccount(){const session=getSession();const forms=document.getElementById('authForms'),panel=document.getElementById('accountPanel');if(session&&session.access_token){forms.style.display='none';panel.style.display='block';document.getElementById('accountUsername').textContent=localStorage.getItem('transportie-username')||'Zalogowane konto';showAuthMessage('Konto aktywne');await loadAccountFavorites();}else{forms.style.display='block';panel.style.display='none';try{const cfg=await authRequest('/api/auth/config');if(!cfg.enabled)showAuthMessage(cfg.message||'Logowanie wymaga konfiguracji Supabase w Render.');else if(cfg.auth_service_reachable===false)showAuthMessage(cfg.message||'Usługa kont Supabase jest obecnie niedostępna.');else showAuthMessage('Zaloguj się lub utwórz konto, używając nazwy użytkownika.');}catch(e){showAuthMessage(e.message);}}await updateAdminAccess();}
async function loginUser(){const username=document.getElementById('authUsername').value.trim().toLowerCase(),password=document.getElementById('authPassword').value;if(!validUsername(username)||!password){showAuthMessage('Wpisz poprawną nazwę użytkownika i hasło.');return;}try{const data=await authRequest('/api/auth/login',{username,password});localStorage.setItem('transportie-session',JSON.stringify(data));localStorage.setItem('transportie-username',username);document.getElementById('authPassword').value='';await refreshAccount();await updateAdminAccess();}catch(e){showAuthMessage(e.message);}}
async function registerUser(){const username=document.getElementById('authUsername').value.trim().toLowerCase(),password=document.getElementById('authPassword').value;if(!validUsername(username)){showAuthMessage('Nazwa musi mieć 3–24 znaki: litery a–z, cyfry, kropka lub podkreślenie.');return;}if(password.length<8){showAuthMessage('Hasło musi mieć co najmniej 8 znaków.');return;}try{const data=await authRequest('/api/auth/signup',{username,password});if(data.access_token){localStorage.setItem('transportie-session',JSON.stringify(data));localStorage.setItem('transportie-username',username);await refreshAccount();await updateAdminAccess();}else{showAuthMessage('Supabase nie zwrócił sesji. W panelu Supabase trzeba wyłączyć potwierdzanie adresu e-mail (Confirm email), ponieważ konta Transportie nie używają e-maila.');}}catch(e){showAuthMessage(e.message);}}
async function logoutUser(){const session=getSession();try{if(session?.access_token)await authRequest('/api/auth/logout',{},session.access_token);}catch(e){}localStorage.removeItem('transportie-session');localStorage.removeItem('transportie-username');localStorage.removeItem('transportie-favorites');await refreshAccount();updateAdminAccess();}
async function updateAdminAccess(){const button=document.getElementById('adminNavButton');if(!button)return;const session=getSession();if(!session?.access_token){button.style.display='none';return;}try{const info=await authRequest('/api/admin/me',null,session.access_token);const gallery=await authRequest('/api/gallery/admin-access',null,session.access_token);const canModerate=!!gallery.can_moderate;button.style.display=(info.is_owner||canModerate)?'block':'none';if(info.is_owner)loadAdminUsers();if(canModerate){loadGalleryQueue();loadPublishedGallery();}}catch(e){button.style.display='none';}}
async function uploadVehiclePhoto(event){
 event.preventDefault();
 const session=getSession(),status=document.getElementById('galleryUploadStatus'),file=document.getElementById('galleryPhotoFile')?.files?.[0];
 if(!session?.access_token){status.textContent='Zaloguj się, aby przesłać zdjęcie.';return;}
 if(!file){status.textContent='Wybierz zdjęcie.';return;}
 const form=new FormData();
 form.append('city',document.getElementById('galleryCity').value);
 form.append('vehicle_code',document.getElementById('galleryVehicleCode').value.trim());
 form.append('caption',document.getElementById('galleryPhotoCaption').value.trim());
 form.append('photo',file);
 const button=event.submitter;if(button)button.disabled=true;
 status.textContent='Przesyłanie zdjęcia do moderacji…';
 try{
  const response=await fetch('/api/gallery/upload',{method:'POST',headers:{Authorization:'Bearer '+session.access_token},body:form,cache:'no-store'});
  const data=await response.json().catch(()=>({}));
  if(!response.ok)throw new Error(data.message||'Nie udało się przesłać zdjęcia.');
  event.target.reset();status.textContent='Zdjęcie przesłane. Pojawi się w karcie pojazdu po akceptacji administratora.';
 }catch(error){status.textContent=error.message;}
 finally{if(button)button.disabled=false;}
}
async function loadGalleryQueue(){
 const session=getSession(),status=document.getElementById('adminGalleryStatus'),box=document.getElementById('adminGalleryQueue');
 if(!status||!box)return;
 if(!session?.access_token){status.textContent='Zaloguj się jako administrator.';return;}
 status.textContent='Pobieranie zdjęć oczekujących…';
 try{
  const data=await authRequest('/api/admin/gallery?status=pending',null,session.access_token);
  const photos=Array.isArray(data.photos)?data.photos:[];
  status.textContent='Oczekujące zdjęcia: '+photos.length;
  box.innerHTML=photos.length?photos.map(photo=>'<article class="admin-gallery-card"><img src="'+safe(photo.url||'')+'" alt="Zdjęcie taboru '+safe(photo.vehicleCode||'')+'" loading="lazy"><div class="admin-gallery-info"><b>'+safe(photo.city==='gdynia'?'Gdynia':'Gdańsk')+' · #'+safe(photo.vehicleCode||'')+'</b><small>Autor: '+safe(photo.uploadedBy||'—')+' · '+safe(photo.createdAt||'')+'</small>'+(photo.caption?'<p>'+safe(photo.caption)+'</p>':'')+'<div class="admin-gallery-actions"><button class="primary" data-gallery-action="approve" data-gallery-id="'+safe(photo.id)+'">Akceptuj</button><button class="secondary admin-delete-button" data-gallery-action="reject" data-gallery-id="'+safe(photo.id)+'">Odrzuć</button></div></div></article>').join(''):'<div class="empty">Brak zdjęć oczekujących na akceptację.</div>';
 }catch(error){status.textContent=error.message;box.innerHTML='';}
}
async function loadPublishedGallery(){
 const session=getSession(),status=document.getElementById('adminPublishedGalleryStatus'),box=document.getElementById('adminPublishedGallery');
 if(!status||!box||!session?.access_token)return;
 status.textContent='Pobieranie opublikowanych zdjęć…';
 try{
  const data=await authRequest('/api/admin/gallery?status=approved',null,session.access_token);
  const photos=Array.isArray(data.photos)?data.photos:[];
  status.textContent='Opublikowane zdjęcia: '+photos.length;
  box.innerHTML=photos.length?photos.map(photo=>'<article class="admin-gallery-card"><img src="'+safe(photo.url||'')+'" alt="Zdjęcie taboru '+safe(photo.vehicleCode||'')+'" loading="lazy"><div class="admin-gallery-info"><b>'+safe(photo.city==='gdynia'?'Gdynia':'Gdańsk')+' · #'+safe(photo.vehicleCode||'')+'</b><small>Autor: '+safe(photo.uploadedBy||'—')+'</small>'+(photo.caption?'<p>'+safe(photo.caption)+'</p>':'')+'<div class="admin-gallery-actions"><button class="secondary admin-delete-button" data-gallery-action="delete" data-gallery-id="'+safe(photo.id)+'">Usuń zdjęcie</button></div></div></article>').join(''):'<div class="empty">Brak opublikowanych zdjęć.</div>';
 }catch(error){status.textContent=error.message;box.innerHTML='';}
}
async function moderateGalleryPhoto(photoId,action,button){
 const session=getSession();if(!session?.access_token)return;
 if((action==='reject'||action==='delete')&&!window.confirm(action==='reject'?'Odrzucić zdjęcie i usunąć je z magazynu?':'Usunąć opublikowane zdjęcie z galerii?'))return;
 if(button)button.disabled=true;
 try{await authRequest('/api/admin/gallery/'+encodeURIComponent(photoId)+'/'+action,{},session.access_token);await loadGalleryQueue();await loadPublishedGallery();}
 catch(error){const status=document.getElementById('adminGalleryStatus');if(status)status.textContent=error.message;if(button)button.disabled=false;}
}
async function loadAdminUsers(){const session=getSession(),status=document.getElementById('adminStatus'),box=document.getElementById('adminUsers');if(!session?.access_token){status.textContent='Zaloguj się na konto właściciela.';return;}status.textContent='Pobieranie użytkowników…';try{const data=await authRequest('/api/admin/users',null,session.access_token);status.textContent='Liczba kont: '+data.users.length;box.innerHTML=data.users.map(u=>{const username=safe(u.username||'bez nazwy'),role=u.role||'user';const options=['user','vip','moderator','admin'].map(r=>'<option value="'+r+'" '+(r===role?'selected':'')+'>'+({user:'Użytkownik',vip:'VIP',moderator:'Moderator',admin:'Administrator'}[r])+'</option>').join('');return '<div class="admin-user-row"><span><b>'+username+'</b><br><small>'+safe(u.created_at||'')+'</small></span><span class="admin-user-actions"><select data-admin-role="'+safe(u.id)+'" style="width:auto;min-width:135px">'+options+'</select><button class="secondary" data-save-role="'+safe(u.id)+'">Zapisz</button><button class="secondary admin-delete-button" data-delete-user="'+safe(u.id)+'" data-delete-username="'+username+'">Usuń konto</button></span></div>';}).join('')||'<div class="empty">Brak kont.</div>';}catch(e){status.textContent=e.message;box.innerHTML='';}}
async function saveUserRole(userId){const session=getSession(),select=document.querySelector('[data-admin-role="'+CSS.escape(userId)+'"]');if(!session?.access_token||!select)return;const button=document.querySelector('[data-save-role="'+CSS.escape(userId)+'"]');if(button)button.disabled=true;try{await authRequest('/api/admin/users/'+encodeURIComponent(userId)+'/role',{role:select.value},session.access_token);document.getElementById('adminStatus').textContent='Ranga została zmieniona.';await loadAdminUsers();}catch(e){document.getElementById('adminStatus').textContent=e.message;if(button)button.disabled=false;}}
async function deleteAdminUser(userId,username,button){const session=getSession();if(!session?.access_token)return;if(!window.confirm('Czy na pewno usunąć konto „'+username+'”? Tej operacji nie można cofnąć.'))return;if(button)button.disabled=true;try{const response=await fetch('/api/admin/users/'+encodeURIComponent(userId),{method:'DELETE',headers:{Authorization:'Bearer '+session.access_token},cache:'no-store'});const data=await response.json().catch(()=>({}));if(!response.ok)throw new Error(data.message||data.msg||'Nie udało się usunąć konta (HTTP '+response.status+').');document.getElementById('adminStatus').textContent='Konto „'+username+'” zostało usunięte.';await loadAdminUsers();}catch(e){document.getElementById('adminStatus').textContent=e.message;if(button)button.disabled=false;}}
document.addEventListener('click',e=>{
 const role=e.target.closest('[data-save-role]');if(role)saveUserRole(role.getAttribute('data-save-role'));
 const galleryAction=e.target.closest('[data-gallery-action]');if(galleryAction)moderateGalleryPhoto(galleryAction.getAttribute('data-gallery-id'),galleryAction.getAttribute('data-gallery-action'),galleryAction);
 const deleteButton=e.target.closest('[data-delete-user]');if(deleteButton)deleteAdminUser(deleteButton.getAttribute('data-delete-user'),deleteButton.getAttribute('data-delete-username')||'to konto',deleteButton);
 const changeStop=e.target.closest('[data-stop-change]');if(changeStop){const search=document.getElementById('stopSearch');if(search){search.focus();search.select();searchStops();}return;}
 const stop=e.target.closest('[data-stop-select]');if(stop){if(document.getElementById('odjazdy')?.classList.contains('active'))selectStopForBoard(stop.getAttribute('data-stop-select'),stop.getAttribute('data-stop-name'),stop.getAttribute('data-stop-platform'));else showStopDepartures(stop.getAttribute('data-stop-select'),stop.getAttribute('data-stop-name'));}
 const route=e.target.closest('[data-schedule-route]');if(route)selectScheduleLine(route.getAttribute('data-schedule-route'));
 const fleet=e.target.closest('[data-departure-vehicle]');if(fleet){const code=fleet.getAttribute('data-departure-vehicle');const vehicle=vehicles.find(v=>String(v.vehicleCode)===String(code));if(vehicle)openVehicleDetails(vehicle);}
});
window.toggleMenu=toggleMenu;window.locateUser=locateUser;window.loginUser=loginUser;window.registerUser=registerUser;window.logoutUser=logoutUser;window.loadAdminUsers=loadAdminUsers;
function brigadeFor(v){const service=String(v.vehicleService||'');if(String(window.transportieCity||'gdansk')==='gdynia')return service.replace(/^GDYNIA-/,'')||'—';const match=service.match(/-(\d{2})$/);return match?match[1]:'—';}
function labelFor(v){const parts=[];if(labelSettings.line)parts.push('Linia '+(v.routeShortName||'?'));if(labelSettings.brigade)parts.push('Brygada '+brigadeFor(v));if(labelSettings.fleet)parts.push('Tabor '+(v.vehicleCode||'?'));return parts.join(' · ')||'Pojazd';}
function isTram(v){const route=String(v.routeShortName||'').trim();const service=String(v.vehicleType||v.type||v.vehicleService||'').toLowerCase();return service.includes('tram')||/^(2|3|4|5|6|7|8|9|10|11|12)$/.test(route);}
function vehicleDelayColor(v){const raw=vehicleValue(v,['delayInSeconds','delay_in_seconds','delay']);if(raw===null||raw===undefined||raw===''||!Number.isFinite(Number(raw)))return '#64748b';const seconds=Number(raw);const lateMinutes=Math.max(0,Math.round(-seconds/60));if(lateMinutes>=6)return '#dc2626';if(lateMinutes>=2)return '#f08c00';return '#159447';}
function vehicleIcon(v){const zoom=map?map.getZoom():14;const line=String(v.routeShortName||'?');if(zoom<=11){const color=vehicleDelayColor(v);const diameter=zoom<=9?18:22;const html='<div class="vehicle-dot vehicle-dot-line" style="width:'+diameter+'px;height:'+diameter+'px;background:'+color+';font-size:'+(zoom<=9?9:10)+'px">'+safe(line)+'</div>';return L.divIcon({className:'vehicle-marker',html,iconSize:[diameter,diameter],iconAnchor:[diameter/2,diameter/2]});}const service=String(v.vehicleService||'—');const fleet=String(v.vehicleCode||'?');const shown=line+'/'+service+'/'+fleet;const tram=isTram(v);const vehicleSvg=tram?'<svg class="vehicle-chip-vehicle" viewBox="0 0 32 32" aria-hidden="true"><rect x="5" y="3.5" width="22" height="23" rx="4" fill="none" stroke="currentColor" stroke-width="2.8"/><path d="M8 11h16M9 17h14M11 26l-3 3m13-3 3 3M16 3V1" fill="none" stroke="currentColor" stroke-width="2.5" stroke-linecap="round"/><circle cx="11" cy="22" r="1.5" fill="currentColor"/><circle cx="21" cy="22" r="1.5" fill="currentColor"/></svg>':'<svg class="vehicle-chip-vehicle" viewBox="0 0 32 32" aria-hidden="true"><rect x="4" y="3" width="24" height="25" rx="5" fill="none" stroke="currentColor" stroke-width="2.8"/><path d="M7 10h18v8H7zM8 24h3m10 0h3M10 28l-2 2m14-2 2 2" fill="none" stroke="currentColor" stroke-width="2.5" stroke-linecap="round" stroke-linejoin="round"/><circle cx="10" cy="22" r="1.7" fill="currentColor"/><circle cx="22" cy="22" r="1.7" fill="currentColor"/></svg>';const rawHeading=v.heading??v.Heading??v.bearing??v.Bearing??v.azimuth??v.Azimuth??v.directionAngle??v.DirectionAngle??v.course??v.Course;const heading=Number(rawHeading);const rotate=rawHeading!==undefined&&rawHeading!==null&&rawHeading!==''&&Number.isFinite(heading)?heading:0;const arrowSvg='<svg class="vehicle-chip-arrow" viewBox="0 0 24 24" style="transform:rotate('+rotate+'deg)" aria-hidden="true"><path d="M3 12h17m-7-7 7 7-7 7" fill="none" stroke="currentColor" stroke-width="3" stroke-linecap="round" stroke-linejoin="round"/></svg>';const html='<div class="vehicle-chip">'+arrowSvg+vehicleSvg+'<span class="vehicle-chip-text">'+safe(shown)+'</span></div>';const width=Math.max(150,Math.min(260,shown.length*7.1+67));return L.divIcon({className:'vehicle-marker',html,iconSize:[width,38],iconAnchor:[width/2,19]});}
function formatDelaySeconds(value){if(value===null||value===undefined||value===''||!Number.isFinite(Number(value)))return 'brak danych';const minutes=Math.round(Number(value)/60);if(minutes>0)return '-'+minutes+' min';if(minutes<0)return '+'+Math.abs(minutes)+' min';return 'punktualnie';}
function vehicleField(label,value,extra){if(value===undefined||value===null||value==='')return '';return '<div class="vehicle-detail-field"><span>'+safe(label)+'</span><b '+(extra||'')+'>'+safe(value)+'</b></div>';}
function vehicleValue(v,keys){for(const key of keys){if(v[key]!==undefined&&v[key]!==null&&v[key]!=='')return v[key];}return null;}
function isolateSelectedVehicleOnMap(code){if(!map)return;Object.entries(markers||{}).forEach(([id,marker])=>{if(id!==String(code)){if(map.hasLayer(marker))map.removeLayer(marker);}else if(!map.hasLayer(marker)){marker.addTo(map);}});Object.values(stopMarkers||{}).forEach(marker=>{if(map.hasLayer(marker))map.removeLayer(marker);});}
function restoreMapAfterVehicleFocus(){if(!map)return;Object.values(markers||{}).forEach(marker=>{if(!map.hasLayer(marker))marker.addTo(map);});updateStopMarkerVisibility();}
function refreshVehicleMapViewport(){
 const section=document.getElementById('mapa'),container=document.getElementById('map');
 if(section){section.classList.add('active');section.style.display='block';section.style.visibility='visible';}
 if(!window.L){if(typeof loadMapLibrary==='function')loadMapLibrary();return;}
 if(!map&&typeof initMap==='function')initMap();
 if(!map)return;
 const redraw=()=>{
  if(!map)return;
  if(container){container.style.display='block';container.style.visibility='visible';container.style.opacity='1';container.style.width='100vw';container.style.height='100dvh';container.style.minHeight='100dvh';}
  try{
   map.invalidateSize({pan:false,animate:false});
   if(window.L&&window.L.TileLayer)map.eachLayer(layer=>{if(layer instanceof window.L.TileLayer)layer.redraw();});
  }catch(error){console.warn('Nie udało się odświeżyć widoku mapy:',error);}
 };
 requestAnimationFrame(()=>requestAnimationFrame(redraw));
 [120,350,700,1100].forEach(delay=>setTimeout(redraw,delay));
}
function openVehicleDetails(v){
 if(!v)return;
 if(vehicleDutyRoutePins&&map){map.removeLayer(vehicleDutyRoutePins);vehicleDutyRoutePins=null;}
 if(vehicleRoutePolyline&&map){map.removeLayer(vehicleRoutePolyline);vehicleRoutePolyline=null;}
 const overlay=document.getElementById('vehicleDetailOverlay'),content=document.getElementById('vehicleDetailContent');
 if(!overlay||!content)return;
 // Always put the live map underneath the vehicle sheet, even when
 // the vehicle was opened from the search, departures or another panel.
 document.querySelectorAll('main section').forEach(section=>section.classList.toggle('active',section.id==='mapa'));
 document.body.classList.remove('panel-open','map-controls-hidden');
 // Re-open and resize the live map before rendering the vehicle sheet.
 refreshVehicleMapViewport();
 if(window.innerWidth<=850)document.querySelectorAll('#bottomNav button').forEach(button=>button.classList.toggle('active',String(button.getAttribute('onclick')||'').includes("'mapa'")));
 const info=v.fleetInfo&&typeof v.fleetInfo==='object'?v.fleetInfo:{};
 const get=(obj,keys)=>vehicleValue(obj,keys);
 const line=get(v,['routeShortName','route','line']);
 const fleet=get(v,['vehicleCode','fleetNumber']);
 const carrier=get(v,['carrier'])||get(info,['carrier','carrirer','operator']);
 const delay=formatDelaySeconds(get(v,['delayInSeconds','delay']));
 const speed=get(v,['speed','speedKmh','velocity']);
 const direction=get(v,['headsign','destination','direction','finalStop','tripHeadsign']);
 const brigade=brigadeFor(v);
 // GTFS-Realtime in Gdynia may omit route_id even when trip_id is present.
 // Gdynia endpoints resolve the actual route from trip_id / vehicle block;
 // keep a non-empty path segment instead of generating a broken // URL.
 const routeId=get(v,['routeId','route_id'])||(String(window.transportieCity||'gdansk')==='gdynia'?'gdynia':(get(v,['tripId','trip_id'])?'unknown':null));
 const tripId=get(v,['tripId','trip_id']);
 const fields=
  vehicleField('Linia',line)+
  vehicleField(String(window.transportieCity||'gdansk')==='gdynia'?'Blok GTFS':'Brygada',brigade)+
  vehicleField('Numer taborowy',fleet==null?null:'#'+fleet)+
  vehicleField('Przewoźnik',carrier)+
  vehicleField('Opóźnienie',delay,'class="vehicle-delay"')+
  vehicleField('Prędkość',speed==null?null:String(speed)+' km/h');
 const routeStops='<div class="vehicle-detail-section">'+
  '<div id="vehicleRouteStops" class="vehicle-detail-stops"><div class="vehicle-detail-empty">Pobieranie przystanków z rozkładu '+(window.transportieCity==='gdynia'?'ZKM':'ZTM')+'…</div></div></div>';

 const specs=[
  ['Marka',['brand','make','manufacturer']],
  ['Model',['model','vehicleModel']],
  ['Liczba siedzeń',['seats','seatCount','seatingCapacity','numberOfSeats','placesSeated']],
  ['Długość autobusu',['length','vehicleLength','lengthMeters','length_m']],
  ['Rok produkcji',['productionYear','year','manufactureYear']],
  ['Miejsca stojące',['standingPlaces','standing','standingCapacity','placesStanding']],
  ['USB',['usb','USB','hasUsb','usbPorts']],
  ['AED',['aed','AED','hasAed']],
  ['Rampa',['ramp','hasRamp','wheelchairRamp']],
  ['Typ autobusu',['busType','vehicleType','type','vehicle_kind']],
  ['Ilość drzwi',['doors','doorCount','numberOfDoors']]
 ];
 const technicalRows=specs.map(([label,keys])=>{
  const value=get(info,keys)||get(v,keys);
  if(value===null)return '';
  const display=typeof value==='boolean'?(value?'Tak':'Nie'):String(value)+(label==='Długość autobusu'&&!/m\s*$/.test(String(value))?' m':'');
  return vehicleField(label,display);
 }).join('');
 const technical=technicalRows?'<div class="vehicle-detail-section"><h3>Dane techniczne</h3><div class="vehicle-detail-grid">'+technicalRows+'</div></div>':'';
  const vehicleTab='<div class="vehicle-detail-section"><h3>Informacje o pojeździe</h3><div class="vehicle-detail-grid">'+(fields||'<div class="vehicle-detail-empty">Brak danych pojazdu.</div>')+'</div></div>'+technical;
 const gdyniaDuty=String(window.transportieCity||'gdansk')==='gdynia';const brigadeTab='<div class="vehicle-detail-section"><h3>'+(gdyniaDuty?'Rozkład bloku GTFS Gdyni':'Rzeczywisty rozkład brygady ZTM')+'</h3><div class="vehicle-brigade-note">'+(gdyniaDuty?'Blok GTFS <b>'+safe(brigade)+'</b> · kursy przypisane w pliku GTFS do tego samego bloku pojazdu. To nie jest potwierdzony numer brygady operatora.':'Brygada <b>'+safe(brigade)+'</b> · zadanie '+safe(get(v,['vehicleService'])||'—')+' · rozkład na dziś z danych ZTM.')+'</div><div id="vehicleBrigadeCourses" class="vehicle-duty-courses" style="background:#101112!important;color:#f2f4f4!important"><div class="vehicle-detail-empty">Pobieranie rozkładu pojazdu…</div></div></div>';
 content.innerHTML=
  '<div class="vehicle-detail-head"><div class="vehicle-detail-line">'+safe(line||'—')+'</div><div><div class="vehicle-detail-type">'+(isTram(v)?'🚊 Tramwaj':'🚌 Autobus')+' · POJAZD LIVE</div><div class="vehicle-detail-title">'+safe(direction||'Kurs w trakcie')+'</div><span class="vehicle-live-status">● Pozycja GPS na żywo</span></div></div>'+
  '<div class="vehicle-detail-meta"><strong>#'+safe(fleet||'—')+'</strong><span>·</span><span>'+(String(window.transportieCity||'gdansk')==='gdynia'?'Blok GTFS ':'Brygada ')+safe(brigade)+'</span><span>·</span><span>'+safe(speed==null?'—':String(speed)+' km/h')+'</span><span>·</span><span>'+safe(delay)+'</span><span>·</span><span>GPS '+(window.transportieCity==='gdynia'?'ZKM':'ZTM')+': '+safe(formatZtmTimestamp(get(v,['generated','dataGenerated','DataGenerated']))||'—')+'</span></div>'+
  '<div class="vehicle-detail-tabs"><button type="button" class="active" data-vehicle-tab="route">TRASA</button><button type="button" data-vehicle-tab="vehicle">POJAZD</button><button type="button" data-vehicle-tab="brigade" aria-label="Rozkład brygady">ROZKŁAD BRYGADY</button></div>'+
  '<div class="vehicle-tab-panel active" data-vehicle-panel="route">'+routeStops+'</div>'+
  '<div class="vehicle-tab-panel" data-vehicle-panel="vehicle">'+vehicleTab+'</div>'+
  '<div class="vehicle-tab-panel" data-vehicle-panel="brigade" style="background:#101112!important;color:#f2f4f4!important;min-height:100%">'+brigadeTab+'</div>';
 content.querySelectorAll('[data-vehicle-tab]').forEach(button=>button.addEventListener('click',()=>selectVehicleTab(button.dataset.vehicleTab,button)));
overlay.classList.add('open');
 overlay.setAttribute('aria-hidden','false');
 document.body.classList.add('vehicle-detail-open','vehicle-map-focus');
 // Keep the live map and its tiles visible beneath the sheet on mobile Safari/PWA.
 refreshVehicleMapViewport();
 selectedVehicleCode=String(v.vehicleCode||'');
 // Keep the full map, other vehicles and stop markers visible behind the sheet.
 updateVehicleFavoriteButton();
 if(vehicleRouteStopsTimer){clearInterval(vehicleRouteStopsTimer);vehicleRouteStopsTimer=null;}
 vehicleRouteLastProgress=null;vehicleRouteStopsInFlight=false;
 loadVehicleRouteStops(routeId,tripId,selectedVehicleCode,v);
 loadVehicleDuty(get(v,['routeId','route_id'])||(String(window.transportieCity||'gdansk')==='gdynia'?'gdynia':null),get(v,['vehicleService','vehicle_service','BusServiceName','busServiceName']),tripId);
 vehicleRouteStopsTimer=setInterval(()=>{
  if(String(selectedVehicleCode)!==String(v.vehicleCode||''))return;
  const latest=Array.isArray(vehicles)?vehicles.find(item=>String(item.vehicleCode||'')===String(v.vehicleCode||'')):null;
  if(latest)loadVehicleRouteStops(routeId,tripId,selectedVehicleCode,latest,true);
 },15000);
}
async function loadVehicleRouteStops(routeId,tripId,vehicleCode,vehicle,forceRefresh=false){
 const box=document.getElementById('vehicleRouteStops');
 if(!box)return;
 vehicleRouteStopsInFlight=true;
 const routePanel=box.closest('[data-vehicle-panel="route"]');
 const previousScrollTop=routePanel?routePanel.scrollTop:box.scrollTop;
 if(routeId==null){
  vehicleRouteStopsInFlight=false;
  box.innerHTML='<div class="vehicle-detail-empty">GPS nie przekazał identyfikatora wariantu kursu, więc nie można dopasować dokładnej listy przystanków.</div>';
  return;
 }
 try{
  const lat=vehicle&&vehicle.lat!=null?vehicle.lat:'';
  const lon=vehicle&&vehicle.lon!=null?vehicle.lon:'';
  const delay=vehicle&&vehicle.delay!=null?vehicle.delay:'';
  const service=vehicle&&vehicle.vehicleService!=null?vehicle.vehicleService:'';
  const startTime=vehicle&&vehicle.scheduledTripStartTime?vehicle.scheduledTripStartTime:'';
  const query='?lat='+encodeURIComponent(lat)+'&lon='+encodeURIComponent(lon)+'&delay='+encodeURIComponent(delay)+'&vehicle_service='+encodeURIComponent(service)+'&scheduled_trip_start_time='+encodeURIComponent(startTime)+'&city='+encodeURIComponent(window.transportieCity||'gdansk');
  const routeCacheKey=String(window.transportieCity||'gdansk')+':'+String(routeId)+':'+String(tripId)+':'+String(vehicleCode);
  let data=null;
  const cachedRoute=vehicleRouteDataCache.get(routeCacheKey);
  if(cachedRoute&&!forceRefresh&&Date.now()-cachedRoute.at<60000){data=cachedRoute.data;}
  else{
   let request=vehicleRouteDataInflight.get(routeCacheKey);
   if(!request){
    request=(async()=>{
     const routeResponse=await fetch('/api/vehicle-route/'+encodeURIComponent(routeId)+'/'+encodeURIComponent(tripId)+query,{cache:'no-store',signal:AbortSignal.timeout(60000)});
     const routePayload=await routeResponse.json();
     if(!routeResponse.ok)throw new Error(routePayload.error||'Błąd pobierania rozkładu');
     vehicleRouteDataCache.set(routeCacheKey,{at:Date.now(),data:routePayload});
     while(vehicleRouteDataCache.size>100)vehicleRouteDataCache.delete(vehicleRouteDataCache.keys().next().value);
     return routePayload;
    })();
    vehicleRouteDataInflight.set(routeCacheKey,request);
   }
   try{data=await request;}finally{if(vehicleRouteDataInflight.get(routeCacheKey)===request)vehicleRouteDataInflight.delete(routeCacheKey);}
  }
  if(String(selectedVehicleCode)!==String(vehicleCode))return;
  const stops=Array.isArray(data.stops)?data.stops:[];
  if(!stops.length){
   box.innerHTML='<div class="vehicle-detail-empty">'+(window.transportieCity==='gdynia'?'ZKM':'ZTM')+' nie zwrócił przystanków dla tego wariantu kursu.</div>';
   return;
  }
  const currentIndex=Number(data.currentIndex||0);
  if(vehicleRouteLastProgress!==null&&Math.abs(currentIndex-vehicleRouteLastProgress)<0.08){
   const liveBus=box.querySelector('.course-live-bus'),rows=box.querySelectorAll('.course-stop');
   if(liveBus&&rows.length){const pos=Math.max(0,Math.min(rows.length-1,currentIndex)),lo=Math.floor(pos),hi=Math.min(rows.length-1,lo+1),f=pos-lo;const a=rows[lo]?.querySelector('.course-stop-marker')?.getBoundingClientRect();const b=rows[hi]?.querySelector('.course-stop-marker')?.getBoundingClientRect()||a;const br=box.getBoundingClientRect();if(a){liveBus.style.left=(a.left-br.left+a.width/2)+'px';liveBus.style.top=(a.top-br.top+box.scrollTop+a.height/2+((b.top-a.top)+(b.height-a.height)/2)*f)+'px';}}
   return;
  }
  vehicleRouteLastProgress=currentIndex;
  // Pozycję busika wyliczamy od nowa względem aktualnego układu karty.
  // Stara współrzędna px po odświeżeniu lub przewinięciu listy powodowała uciekanie ikonki.
  const routePoints=stops.filter(stop=>Number.isFinite(Number(stop.lat))&&Number.isFinite(Number(stop.lon))).map(stop=>[Number(stop.lat),Number(stop.lon)]);
  if(vehicleRoutePolyline&&map){map.removeLayer(vehicleRoutePolyline);vehicleRoutePolyline=null;}
  if(map&&routePoints.length>1){vehicleRoutePolyline=L.polyline(routePoints,{color:'#00a56a',weight:5,opacity:.92,lineCap:'round',lineJoin:'round'}).addTo(map);}
  box.innerHTML=stops.map((stop,index)=>{
   const time=stop.estimatedTime&&stop.scheduledTime&&stop.estimatedTime!==stop.scheduledTime
    ?'<span class="course-stop-time"><s>'+safe(stop.scheduledTime)+'</s><strong>'+safe(stop.estimatedTime)+'</strong></span>'
    :'<span class="course-stop-time">'+safe(stop.estimatedTime||stop.scheduledTime||'—')+'</span>';
   const passed=index<Math.floor(currentIndex)?' passed':'';
   const stopName=stop.name||'Przystanek';
   // Numer na liście oznacza kolejność przystanku w kursie, nie stop_code/platform_code.
   const stopOrder=Number(stop.sequence??stop.stopSequence??stop.stop_sequence);
   const stopNumber=Number.isFinite(stopOrder)&&stopOrder>0?String(stopOrder).padStart(2,'0'):String(index+1).padStart(2,'0');
   const stopLabel=stopNumber+'. '+stopName;
   const demandTag=stop.isOnDemand?' <small class="course-stop-demand">(n/z)</small>':'';
   return '<div class="course-stop'+passed+'" data-stop-index="'+index+'"><span class="course-stop-marker" aria-hidden="true"></span><span class="course-stop-name"><b>'+safe(stopLabel)+'</b>'+demandTag+'</span>'+time+'</div>';
  }).join('')+'<div class="course-route-end">KONIEC TRASY</div>';
  if(routePanel)routePanel.scrollTop=previousScrollTop;else box.scrollTop=previousScrollTop;
  // Busik pokazuje bieżącą pozycję: na przystanku albo pomiędzy dwoma przystankami.
  const oldBus=box.querySelector('.course-live-bus');if(oldBus)oldBus.remove();
  const busPosition=Math.max(0,Math.min(stops.length-1,Number(data.currentIndex)||0));
  if(stops.length){
   const position=busPosition;
   const lower=Math.floor(position),upper=Math.min(stops.length-1,lower+1),fraction=position-lower;
   const rows=box.querySelectorAll('.course-stop');
   const boxRect=box.getBoundingClientRect();
   // Pozycję busika licz bezpośrednio ze środków kropek, a nie z wysokości wierszy.
   // Dzięki temu busik trafia dokładnie w oś pionowej linii i środek znacznika.
   const markerAt=i=>rows[i]?.querySelector('.course-stop-marker');
   const markerCenter=i=>{
    const rect=markerAt(i)?.getBoundingClientRect();
    return rect?{x:rect.left-boxRect.left+rect.width/2,y:rect.top-boxRect.top+box.scrollTop+rect.height/2}:null;
   };
   const a=markerCenter(lower),b=markerCenter(upper)||a;
   const x=a?a.x:24;
   const y=a&&b?a.y+(b.y-a.y)*fraction:0;
   const firstCenter=markerCenter(0),lastCenter=markerCenter(rows.length-1);
   if(firstCenter&&lastCenter){
    // Oś zielonej linii wyznaczamy z rzeczywistego środka znacznika,
    // a nie ze stałego przesunięcia CSS — działa identycznie w obu miastach.
    box.style.setProperty('--route-axis-left',firstCenter.x+'px');
    box.style.setProperty('--route-axis-top',firstCenter.y+'px');
    box.style.setProperty('--route-axis-height',Math.max(0,lastCenter.y-firstCenter.y)+'px');
   }
   box.style.position='relative';
   if(stops.length){
   const bus=document.createElement('span');bus.className='course-live-bus';bus.setAttribute('aria-label',fraction>0.08?'Pojazd pomiędzy przystankami':'Pojazd na przystanku');
   bus.innerHTML='<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M5 3h14a2 2 0 0 1 2 2v12a2 2 0 0 1-2 2v2h-2v-2H7v2H5v-2a2 2 0 0 1-2-2V5a2 2 0 0 1 2-2zm0 2v7h14V5H5zm2 9a1.5 1.5 0 1 0 0 3 1.5 1.5 0 0 0 0-3zm10 0a1.5 1.5 0 1 0 0 3 1.5 1.5 0 0 0 0-3z"/></svg>';
   bus.style.left=x+'px';
   // Bez animowania od początku trasy przy każdym odświeżeniu GPS.
  bus.style.transition='none';bus.style.top=y+'px';box.appendChild(bus);
   }
  }

  if(currentIndex>0){
   window.setTimeout(()=>{
    if(String(selectedVehicleCode)!==String(vehicleCode))return;
    box.querySelectorAll('.course-stop.passed').forEach(row=>row.remove());
    // Po usunięciu zaliczonych przystanków oś biegnie od pierwszej
    // widocznej kropki do ostatniej, na pełnej wysokości przewijanej zawartości.
    const axisRows=box.querySelectorAll('.course-stop:not(.passed)');
    const axisCenter=row=>{
     const marker=row?.querySelector('.course-stop-marker')?.getBoundingClientRect();
     const br=box.getBoundingClientRect();
     return marker?{x:marker.left-br.left+marker.width/2,y:marker.top-br.top+box.scrollTop+marker.height/2}:null;
    };
    const axisFirst=axisCenter(axisRows[0]),axisLast=axisCenter(axisRows[axisRows.length-1]);
    if(axisFirst&&axisLast){
     box.style.setProperty('--route-axis-left',axisFirst.x+'px');
     box.style.setProperty('--route-axis-top',axisFirst.y+'px');
     box.style.setProperty('--route-axis-height',Math.max(0,axisLast.y-axisFirst.y)+'px');
    }
    const liveBus=box.querySelector('.course-live-bus');
    const visibleRows=box.querySelectorAll('.course-stop:not(.passed)');
    const markerAt=row=>row?.querySelector('.course-stop-marker')?.getBoundingClientRect();
    const first=markerAt(visibleRows[0]),second=markerAt(visibleRows[1])||first;
    if(liveBus&&first){
     const br=box.getBoundingClientRect();
     const fraction=busPosition-Math.floor(busPosition);
     const y1=first.top-br.top+box.scrollTop+first.height/2;
     const y2=second?second.top-br.top+box.scrollTop+second.height/2:y1;
     liveBus.style.left=(first.left-br.left+first.width/2)+'px';
     liveBus.style.top=(y1+(y2-y1)*fraction)+'px';
    }
   },700);
  }
 }catch(error){
  if(String(selectedVehicleCode)!==String(vehicleCode))return;
  box.innerHTML='<div class="vehicle-detail-empty">'+safe(error.message||'Nie udało się pobrać listy przystanków.')+'</div>';
 }finally{
  vehicleRouteStopsInFlight=false;
 }
}
let vehicleRouteStopsTimer=null;
let vehicleRouteStopsInFlight=false;
const vehicleRouteDataCache=new Map();
const vehicleRouteDataInflight=new Map();
let vehicleRouteLastProgress=null;
function expandVehicleCard(){const card=document.querySelector('.vehicle-detail-card');if(!card)return;const h=window.innerHeight;const next=card.getBoundingClientRect().height<h*.88?h*.92:h*.53;card.style.height=next+'px';const actions=document.querySelector('.vehicle-detail-actions');if(actions)actions.style.bottom=next+'px';}
async function shareVehicleDetails(){const v=Array.isArray(vehicles)?vehicles.find(item=>String(item.vehicleCode||'')===String(selectedVehicleCode)):null;if(!v)return;const text='Transportie · linia '+(v.routeShortName||'—')+' · tabor #'+(v.vehicleCode||'—')+' · '+(v.headsign||v.direction||'');try{if(navigator.share)await navigator.share({title:'Pojazd w Transportie',text});else if(navigator.clipboard)await navigator.clipboard.writeText(text);}catch(error){}}
function closeVehicleDetails(){if(vehicleRoutePolyline&&map){map.removeLayer(vehicleRoutePolyline);vehicleRoutePolyline=null;}if(vehicleDutyRoutePins&&map){map.removeLayer(vehicleDutyRoutePins);vehicleDutyRoutePins=null;}vehicleRouteLastProgress=null;vehicleRouteStopsInFlight=false;restoreMapAfterVehicleFocus();const overlay=document.getElementById('vehicleDetailOverlay');if(overlay){overlay.classList.remove('open');overlay.setAttribute('aria-hidden','true');}document.body.classList.remove('vehicle-detail-open','vehicle-map-focus');selectedVehicleCode=null;if(vehicleRouteStopsTimer){clearInterval(vehicleRouteStopsTimer);vehicleRouteStopsTimer=null;}}
function formatZtmTimestamp(value){if(!value)return '';const d=new Date(value);return Number.isNaN(d.getTime())?String(value):d.toLocaleTimeString('pl-PL',{hour:'2-digit',minute:'2-digit',second:'2-digit'});}
async function showDutyCourseOnMap(course,vehicleCode){
 if(!course||!map)return;
 const city=String(window.transportieCity||'gdansk');
 let stops=Array.isArray(course.stops)?course.stops.slice():[];
 let locatedStops=stops.filter(stop=>stop.lat!==null&&stop.lat!==undefined&&stop.lat!==''&&stop.lon!==null&&stop.lon!==undefined&&stop.lon!==''&&Number.isFinite(Number(stop.lat))&&Number.isFinite(Number(stop.lon)));
 let points=locatedStops.map(stop=>[Number(stop.lat),Number(stop.lon)]);
 if(points.length<2&&course.tripId){
  try{
   const routeId=course.routeId||'gdynia';
   const response=await fetch('/api/vehicle-route/'+encodeURIComponent(routeId)+'/'+encodeURIComponent(course.tripId)+'?city='+encodeURIComponent(city),{cache:'no-store'});
   const payload=await response.json();
   if(response.ok&&Array.isArray(payload.stops)){
    stops=payload.stops;
    locatedStops=stops.filter(stop=>stop.lat!==null&&stop.lat!==undefined&&stop.lat!==''&&stop.lon!==null&&stop.lon!==undefined&&stop.lon!==''&&Number.isFinite(Number(stop.lat))&&Number.isFinite(Number(stop.lon)));
    points=locatedStops.map(stop=>[Number(stop.lat),Number(stop.lon)]);
   }
  }catch(error){console.warn('Nie udało się pobrać geometrii kursu:',error);}
 }
 if(points.length<2){
  const note=document.querySelector('#vehicleBrigadeCourses .vehicle-duty-current-note');
  if(note)note.textContent='Brak współrzędnych przystanków dla tego kursu — nie można narysować go na mapie.';
  return;
 }
 if(vehicleRoutePolyline){map.removeLayer(vehicleRoutePolyline);vehicleRoutePolyline=null;}if(vehicleDutyRoutePins){map.removeLayer(vehicleDutyRoutePins);vehicleDutyRoutePins=null;}
 restoreMapAfterVehicleFocus();
 const overlay=document.getElementById('vehicleDetailOverlay');
 if(overlay){overlay.classList.remove('open');overlay.setAttribute('aria-hidden','true');}
 document.body.classList.remove('vehicle-detail-open','vehicle-map-focus');
 selectedVehicleCode=null;
 if(vehicleRouteStopsTimer){clearInterval(vehicleRouteStopsTimer);vehicleRouteStopsTimer=null;}
 vehicleRoutePolyline=L.polyline(points,{color:'#00b878',weight:6,opacity:.96,lineCap:'round',lineJoin:'round'}).addTo(map);
 const routePins=L.layerGroup();vehicleDutyRoutePins=routePins;
 locatedStops.forEach((stop,index)=>{
  const point=[Number(stop.lat),Number(stop.lon)];
  L.circleMarker(point,{radius:index===0||index===locatedStops.length-1?6:4,color:'#00a56a',weight:2,fillColor:'#00a56a',fillOpacity:1}).bindTooltip(safe(stop.name||('Przystanek '+(index+1)))).addTo(routePins);
 });
 routePins.addTo(map);
 const bounds=vehicleRoutePolyline.getBounds();
 map.fitBounds(bounds,{padding:[45,45],maxZoom:16,animate:true});
 const marker=markers&&markers[String(vehicleCode||'')];
 if(marker){
  const fleet=String(vehicleCode||'');
  marker.bindTooltip('#'+fleet,{permanent:true,direction:'top',className:'vehicle-duty-fleet-label',offset:[0,-12]}).openTooltip();
 }
}
function jumpToCurrentVehicleCourse(){const box=document.getElementById('vehicleBrigadeCourses');if(!box)return;const current=box.querySelector('.vehicle-duty-course.is-current');if(current)current.scrollIntoView({behavior:'smooth',block:'center'});else{const note=box.querySelector('.vehicle-duty-current-note');if(note)note.textContent='Teraz nie trwa żaden kurs tej brygady według godzin rozkładowych.';}}
const vehicleDutyBrowserCache=new Map();
const vehicleDutyBrowserInflight=new Map();
async function loadVehicleDuty(routeId,service,tripId){
 const requestedVehicleCode=String(selectedVehicleCode||'');
 const box=document.getElementById('vehicleBrigadeCourses');if(!box)return;
 const city=String(window.transportieCity||'gdansk');
 if(routeId==null||(!service&&!tripId)){box.innerHTML='<div class="vehicle-detail-empty">GPS nie przekazał identyfikatora brygady ani kursu, więc nie można dopasować rozkładu.</div>';return;}
 const today=new Date().toLocaleDateString('sv-SE',{timeZone:'Europe/Warsaw'});
 const cacheKey=city+':'+today+':'+String(routeId)+':'+String(service||'')+':'+String(tripId||'');
 try{
  let data=null;
  const cached=vehicleDutyBrowserCache.get(cacheKey);
  if(cached&&Date.now()-cached.at<10*60*1000)data=cached.data;
  if(!data){
   let request=vehicleDutyBrowserInflight.get(cacheKey);
   if(!request){
    request=(async()=>{const response=await fetch('/api/vehicle-duty/'+encodeURIComponent(routeId||'')+'/'+encodeURIComponent(service||'—')+'?city='+encodeURIComponent(window.transportieCity||'gdansk')+'&trip_id='+encodeURIComponent(tripId||''),{cache:'no-store',signal:AbortSignal.timeout(90000)});const payload=await response.json().catch(()=>({error:'Serwer zwrócił nieprawidłową odpowiedź JSON.'}));if(!response.ok)throw new Error(payload.error||'Nie udało się pobrać rozkładu brygady.');vehicleDutyBrowserCache.set(cacheKey,{at:Date.now(),data:payload});while(vehicleDutyBrowserCache.size>80)vehicleDutyBrowserCache.delete(vehicleDutyBrowserCache.keys().next().value);return payload;})();
    vehicleDutyBrowserInflight.set(cacheKey,request);
   }
   try{data=await request;}finally{if(vehicleDutyBrowserInflight.get(cacheKey)===request)vehicleDutyBrowserInflight.delete(cacheKey);}
  }
  if(!document.getElementById('vehicleBrigadeCourses')||!document.body.classList.contains('vehicle-detail-open')||String(selectedVehicleCode||'')!==requestedVehicleCode)return;
  const courses=Array.isArray(data.courses)?data.courses:[];
  if(!courses.length){box.innerHTML='<div class="vehicle-detail-empty">Brak kursów tej brygady w dzisiejszym rozkładzie ZTM.</div>';return;}
  const now=new Date(),nowMinutes=now.getHours()*60+now.getMinutes();
  const toMinutes=value=>{const m=String(value||'').match(/(\d{1,2}):(\d{2})/);return m?Number(m[1])*60+Number(m[2]):-1;};
  const updateDutyTimelineLines=()=>{
   box.querySelectorAll('.vehicle-duty-timeline').forEach(timeline=>{
    const pins=Array.from(timeline.querySelectorAll(':scope > .vehicle-duty-timeline-stop .vehicle-duty-pin')).filter(pin=>pin.getClientRects().length);
    if(!pins.length)return;
    const rect=timeline.getBoundingClientRect(),first=pins[0].getBoundingClientRect(),last=pins[pins.length-1].getBoundingClientRect();
    const top=first.top+first.height/2-rect.top,end=last.top+last.height/2-rect.top;
    timeline.style.setProperty('--duty-line-top',top+'px');
    timeline.style.setProperty('--duty-line-height',Math.max(0,end-top)+'px');
   });
  };
  const currentIndex=courses.findIndex(course=>{const start=toMinutes(course.startTime),end=toMinutes(course.endTime);return start>=0&&end>=0&&(end>=start?(nowMinutes>=start&&nowMinutes<=end):(nowMinutes>=start||nowMinutes<=end));});
  const stopMarkup=(stop,index,total,expanded)=>'<div class="vehicle-duty-timeline-stop'+(index===0?' is-first':'')+(index===total-1?' is-last':'')+(expanded?'':' is-collapsed')+'"><time>'+safe(stop.time||'—')+'</time><span class="vehicle-duty-pin" aria-hidden="true"></span><div class="vehicle-duty-stop-info"><strong>'+safe(stop.name||'Przystanek')+(stop.code?' '+safe(stop.code):'')+'</strong>'+(stop.isOnDemand||stop.onDemand?' <small>(n/ż)</small>':'')+(expanded&&stop.note?'<small>'+safe(stop.note)+'</small>':'')+'</div></div>';
  const courseDistanceCache=new Map();
  const courseDistancePoints=course=>(course.stops||[]).map(stop=>{
   const lat=Number(stop.lat??stop.stopLat??stop.stop_lat??stop.latitude);
   const lon=Number(stop.lon??stop.stopLon??stop.stop_lon??stop.longitude);
   return Number.isFinite(lat)&&Number.isFinite(lon)&&lat>=-90&&lat<=90&&lon>=-180&&lon<=180?[lon,lat]:null;
  }).filter(Boolean);
  const loadCourseDistanceKm=async course=>{
   const direct=Number(course.distanceKm??course.distance_km??course.distance);
   if(Number.isFinite(direct)&&direct>0)return direct;
   const points=courseDistancePoints(course);
   if(points.length<2)return null;
   const key=points.map(point=>point.map(value=>value.toFixed(5)).join(',')).join(';');
   if(courseDistanceCache.has(key))return courseDistanceCache.get(key);
   const pending=(async()=>{
    try{
     const coordinates=points.map(point=>point.join(',')).join(';');
     const response=await fetch('https://router.project-osrm.org/route/v1/driving/'+coordinates+'?overview=false&steps=false');
     if(!response.ok)throw new Error('route unavailable');
     const payload=await response.json();
     const route=payload.routes&&payload.routes[0];
     const metres=route&&Array.isArray(route.legs)?route.legs.reduce((sum,leg)=>sum+Number(leg.distance||0),0):0;
     return metres>0?metres/1000:null;
    }catch(error){return null;}
   })();
   courseDistanceCache.set(key,pending);
   return pending;
  };
  const renderCourse=(course,index)=>{
   const stops=Array.isArray(course.stops)?course.stops:[];
   const isCurrent=index===currentIndex;
   const title=course.routeShortName||course.direction||('Kurs '+(course.order||index+1));
   const startTime=course.startTime||stops[0]?.time||'—';
   const endTime=course.endTime||stops[stops.length-1]?.time||'—';
   const start=toMinutes(startTime),end=toMinutes(endTime);
   const duration=course.durationMinutes!=null?Number(course.durationMinutes):(start>=0&&end>=0?Math.max(0,(end-start+1440)%1440):null);
   const durationLabel=duration==null||!Number.isFinite(duration)?'—':Math.floor(duration/60)+'h '+(duration%60)+'min';
   const directDistance=Number(course.distanceKm??course.distance_km??course.distance);
   const distanceLabel=Number.isFinite(directDistance)&&directDistance>0?safe(directDistance.toFixed(2))+' km':'Obliczanie…';
   const fleetLabel=requestedVehicleCode?'#'+safe(requestedVehicleCode):'';
   const middle='<div class="vehicle-duty-mid-course"><span></span><span></span><div class="vehicle-duty-mid-content">'+
    '<div class="vehicle-duty-course-meta">Czas przejazdu: '+durationLabel+'</div>'+
    '<div class="vehicle-duty-course-meta">Dystans: <span data-duty-distance="'+index+'">'+distanceLabel+'</span></div>'+
    '<button type="button" class="vehicle-duty-map-button" data-duty-map="'+index+'">Pokaż na mapie'+(fleetLabel?' '+fleetLabel:'')+'</button>'+
    (stops.length>2?'<button type="button" class="vehicle-duty-expand" data-duty-expand="'+index+'" data-expanded="false">ROZWIŃ <span aria-hidden="true">⌄</span></button>':'')+

    '</div></div>';
   const timelineMarkup=expanded=>'<div class="vehicle-duty-timeline">'+(stops.length?stopMarkup(stops[0],0,stops.length,expanded):'')+
    (stops.length>1?middle:'')+
    (expanded?stops.slice(1).map((stop,i)=>stopMarkup(stop,i+1,stops.length,true)).join(''):(stops.length>1?stopMarkup(stops[1],1,stops.length,false):''))+'</div>';
   return '<article class="vehicle-duty-course'+(isCurrent?' is-current':'')+'">'+
    '<div class="vehicle-duty-course-heading"><span>'+(isCurrent?'Aktualny kurs:':safe(title))+'</span><small>'+safe(startTime)+' – '+safe(endTime)+'</small></div>'+
    timelineMarkup(false)+
   '</article>';
  };
  const parts=[];
  courses.forEach((course,index)=>{
   if(index>0){
    const gap=toMinutes(course.startTime)-toMinutes(courses[index-1].endTime);
    if(gap>0&&gap<=180)parts.push('<div class="vehicle-duty-break"><span>'+gap+' min</span><i></i><strong>Przerwa</strong></div>');
   }
   parts.push(renderCourse(course,index));
  });
  box.innerHTML='<button type="button" class="vehicle-duty-jump" onclick="jumpToCurrentVehicleCourse()">PRZENIEŚ DO AKTUALNEGO KURSU ↓</button><div class="vehicle-duty-source">Rozkład ZTM · '+safe(data.date||'dzisiaj')+' · '+safe(data.count||courses.length)+' kursów</div><div class="vehicle-duty-current-note" aria-live="polite"></div>'+parts.join('');
  requestAnimationFrame(updateDutyTimelineLines);
  courses.forEach((course,index)=>{
   const label=box.querySelector('[data-duty-distance="'+index+'"]');
   if(!label)return;
   loadCourseDistanceKm(course).then(distance=>{if(!label.isConnected)return;label.textContent=distance==null?'—':distance.toFixed(2)+' km';});
  });
  box.querySelectorAll('[data-duty-map]').forEach(button=>button.addEventListener('click',()=>{
   const index=Number(button.getAttribute('data-duty-map'));
   const course=courses[index];if(course)showDutyCourseOnMap(course,requestedVehicleCode);
  }));
  box.addEventListener('click',event=>{
   const button=event.target.closest('[data-duty-expand]');
   if(!button||!box.contains(button))return;
   const index=Number(button.getAttribute('data-duty-expand'));
   const course=courses[index];if(!course)return;
   const timeline=button.closest('.vehicle-duty-course')?.querySelector('.vehicle-duty-timeline');
   if(!timeline)return;
   const isExpanded=button.dataset.expanded==='true';
   const stops=Array.isArray(course.stops)?course.stops:[];
   const startTime=course.startTime||stops[0]?.time||'—',endTime=course.endTime||stops[stops.length-1]?.time||'—';
   const start=toMinutes(startTime),end=toMinutes(endTime);
   const duration=course.durationMinutes!=null?Number(course.durationMinutes):(start>=0&&end>=0?Math.max(0,(end-start+1440)%1440):null);
   const durationLabel=duration==null||!Number.isFinite(duration)?'—':Math.floor(duration/60)+'h '+(duration%60)+'min';
   const distanceLabel='Obliczanie…';
   const fleetLabel=requestedVehicleCode?'#'+safe(requestedVehicleCode):'';
   const middle='<div class="vehicle-duty-mid-course"><span></span><span></span><div class="vehicle-duty-mid-content"><div class="vehicle-duty-course-meta">Czas przejazdu: '+durationLabel+'</div><div class="vehicle-duty-course-meta">Dystans: <span data-duty-distance="'+index+'">'+distanceLabel+'</span></div><button type="button" class="vehicle-duty-map-button" data-duty-map="'+index+'">Pokaż na mapie'+(fleetLabel?' '+fleetLabel:'')+'</button><button type="button" class="vehicle-duty-expand" data-duty-expand="'+index+'" data-expanded="'+String(!isExpanded)+'">'+(isExpanded?'ROZWIŃ <span aria-hidden="true">⌄</span>':'ZWIŃ <span aria-hidden="true">⌃</span>')+'</button></div></div>';
   timeline.innerHTML=(stops.length?stopMarkup(stops[0],0,stops.length,!isExpanded):'')+(stops.length>1?middle:'')+(isExpanded?stops.slice(1).map((stop,i)=>stopMarkup(stop,i+1,stops.length,true)).join(''):(stops.length>1?stopMarkup(stops[1],1,stops.length,false):''));
   requestAnimationFrame(updateDutyTimelineLines);
   const distanceNode=timeline.querySelector('[data-duty-distance="'+index+'"]');
   if(distanceNode)loadCourseDistanceKm(course).then(distance=>{if(distanceNode.isConnected)distanceNode.textContent=distance==null?'—':distance.toFixed(2)+' km';});
  });
  if(currentIndex<0){const note=box.querySelector('.vehicle-duty-current-note');if(note)note.textContent='Aktualnie nie trwa żaden kurs według godzin rozkładowych.';}
 }catch(error){box.innerHTML='<div class="vehicle-detail-empty">'+safe(error.message||'Błąd pobierania danych ZTM.')+'</div>';}
}
function updateVehicleDetailsLive(v){if(!v||String(selectedVehicleCode)!==String(v.vehicleCode||''))return;const meta=document.querySelector('#vehicleDetailContent .vehicle-detail-meta');if(!meta)return;const gdynia=String(window.transportieCity||'gdansk')==='gdynia',delay=formatDelaySeconds(vehicleValue(v,['delayInSeconds','delay'])),speed=vehicleValue(v,['speed','speedKmh','velocity']),fleet=vehicleValue(v,['vehicleCode','fleetNumber']),brigade=brigadeFor(v);meta.innerHTML='<strong>#'+safe(fleet||'—')+'</strong><span>·</span><span>'+(gdynia?'Blok GTFS ':'Brygada ')+safe(brigade)+'</span><span>·</span><span>'+safe(speed==null?'—':String(speed)+' km/h')+'</span><span>·</span><span>'+safe(delay)+'</span><span>·</span><span>GPS '+(gdynia?'ZKM':'ZTM')+': '+safe(formatZtmTimestamp(vehicleValue(v,['generated','dataGenerated','DataGenerated']))||'—')+'</span>';}
function selectVehicleTab(tab,button){const root=document.getElementById('vehicleDetailContent');if(!root)return;root.querySelectorAll('[data-vehicle-tab]').forEach(x=>x.classList.toggle('active',x===button));root.querySelectorAll('[data-vehicle-panel]').forEach(x=>x.classList.toggle('active',x.getAttribute('data-vehicle-panel')===tab));}
window.selectVehicleTab=selectVehicleTab;
window.openVehicleDetails=openVehicleDetails;window.closeVehicleDetails=closeVehicleDetails;
let selectedVehicleCode=null;
let vehicleRoutePolyline=null;
let vehicleDutyRoutePins=null;
function refreshTooltips(){vehicles.forEach(v=>{const id=String(v.vehicleCode||'');if(markers[id]){const icon=vehicleIcon(v),html=icon.options&&icon.options.html||'';if(markers[id]._transportieIconHtml!==html){markers[id].setIcon(icon);markers[id]._transportieIconHtml=html;}}});}
// Zgodność ze starszymi elementami HTML, które mogą jeszcze wywoływać searchStops().
function normalizeSearchText(value){
 return String(value==null?'':value).normalize('NFD').replace(/[\u0300-\u036f]/g,'').toLowerCase().trim();
}
async function loadAnnouncements(force=false){
 const status=document.getElementById('announcementsStatus'),box=document.getElementById('announcementsList');
 if(!status||!box)return;
 status.textContent='Pobieranie oficjalnych komunikatów ZTM…';
 try{
  const response=await fetch('/api/announcements',{cache:force?'no-store':'default'});
  const data=await response.json();
  if(!response.ok)throw new Error(data.error||'Błąd pobierania komunikatów.');
  const items=Array.isArray(data.announcements)?data.announcements:[];
  status.textContent='Aktywne komunikaty: '+items.length+' · Aktualizacja: '+(data.generationDate||'brak danych')+' · Źródło: ZTM Gdańsk';
  box.innerHTML=items.length?items.map(item=>{
   const lines=Array.isArray(item.lineNumbers)?item.lineNumbers.join(', '):String(item.lineNumbers||'');
   const body=[item.summary,item.content].filter(Boolean).join('\\n\\n');
   const dates=[item.publishFrom?'Od: '+item.publishFrom:'',item.publishTo?'Do: '+item.publishTo:''].filter(Boolean).join(' · ');
   return '<article style="padding:14px 0;border-bottom:1px solid var(--line)"><h3 style="margin:0 0 7px">'+safe(item.title||'Komunikat ZTM')+'</h3>'+
    (lines?'<div class="small-note" style="margin-bottom:7px">Linie: '+safe(lines)+'</div>':'')+
    (body?'<p style="white-space:pre-line;margin:0 0 7px;line-height:1.5">'+safe(body)+'</p>':'')+
    (dates?'<small class="small-note">'+safe(dates)+'</small>':'')+
    (item.url?'<div style="margin-top:7px"><a href="'+safe(item.url)+'" target="_blank" rel="noopener noreferrer">Więcej informacji</a></div>':'')+
   '</article>';
  }).join(''):'<div class="empty">Brak aktywnych komunikatów ZTM.</div>';
 }catch(error){
  status.textContent='Nie udało się pobrać komunikatów ZTM.';
  box.innerHTML='<div class="empty">'+safe(error.message)+'</div>';
 }
}
window.loadAnnouncements=loadAnnouncements;
function searchStops(){
 const input=document.getElementById('stopSearch');
 const box=document.getElementById('stopSearchResults');
 if(!input||!box)return;
 const q=(input.value||'').trim().toLowerCase();
 const matches=(Array.isArray(allStops)?allStops:[]).filter(stop=>{const fields=[stop.stopName,stop.stopDesc,stop.stop_name,stop.subName,stop.sub_name,stop.stopCode,stop.stop_code,stop.stopId,stop.stop_id];return !q||normalizeSearchText(fields.join(' ')).includes(normalizeSearchText(q));}).slice(0,100);
 box.innerHTML=matches.length?matches.map(stop=>{const name=stop.stopName||stop.stopDesc||'Przystanek';const platform=String(stop.subName||stop.sub_name||stop.platform||stop.platformCode||stop.stopCode||stop.stop_code||'').trim();return '<button type="button" class="stop-search-option" data-stop-select="'+safe(stop.stopId||stop.stop_id||stop.id)+'" data-stop-name="'+safe(name)+'" data-stop-platform="'+safe(platform)+'"><span>'+safe(name)+'</span>'+(platform?'<b class="stop-platform-badge">'+safe(platform)+'</b>':'')+'</button>';}).join(''):'<div class="empty">Nie znaleziono przystanków.</div>';
}
window.searchStops=searchStops;
async function selectStopForBoard(id,name,platform){
 const box=document.getElementById('selectedStopDepartures');
 const results=document.getElementById('stopSearchResults');
 const input=document.getElementById('stopSearch');
 if(!box)return;
 const stopName=name||'Przystanek';
 const platformLabel=String(platform||'').trim();
 if(input)input.value=stopName+(platformLabel?' '+platformLabel:'');
 if(results)results.innerHTML='<button type="button" class="stop-board-change" data-stop-change>Zmień przystanek</button>';
 box.innerHTML='<div class="stop-board-heading"><div><small>'+(window.transportieCity==='gdynia'?'ODJAZDY WG ROZKŁADU ZKM':'AKTUALNE ODJAZDY ZTM')+'</small><h3>'+safe(stopName)+(platformLabel?' · '+safe(platformLabel):'')+'</h3></div><span class="stop-board-live"><i></i> '+(window.transportieCity==='gdynia'?'Rozkład':'Na żywo')+'</span></div><div class="empty">Pobieranie odjazdów…</div>';
 try{
  const response=await fetch('/api/departures/'+encodeURIComponent(id)+'?city='+encodeURIComponent(window.transportieCity||'gdansk'),{cache:'no-store'});
  const data=await response.json();
  if(!response.ok)throw new Error(data.error||'Nie udało się pobrać odjazdów.');
  const rows=Array.isArray(data.departures)?data.departures:[];
  if(!rows.length){box.innerHTML='<div class="stop-board-heading"><div><small>AKTUALNE ODJAZDY ZTM</small><h3>'+safe(stopName)+'</h3></div><span class="stop-board-live"><i></i> Na żywo</span></div><div class="empty">Brak najbliższych odjazdów w aktualnym źródle ZTM.</div>';return;}
  const cards=rows.map(d=>{
   const line=d.routeShortName||d.route||d.routeId||'—';
   const direction=d.headsign||d.direction||d.destination||'Kierunek nieznany';
   const fleet=d.vehicleCode??d.vehicleId??d.vehicleNumber??d.fleetNumber;
   const theoretical=d.theoreticalTime||d.theoretical_time||d.scheduledTime||d.scheduled_time||'';
   const actual=d.estimatedTime||d.estimated_time||d.estimatedDepartureTime||d.estimated_departure_time||d.expectedTime||d.plannedDepartureTime||d.planned_departure_time||d.departureTime||d.departure_time||d.arrivalTime||d.arrival_time||d.time||theoretical;
   const time=value=>{const parsed=parseStopTime(value);return parsed?parsed.toLocaleTimeString('pl-PL',{hour:'2-digit',minute:'2-digit'}):(String(value||'').match(/\\d{1,2}:\\d{2}/)||[])[0]||'—';};
   const delay=d.delayInSeconds??d.delay_in_seconds;
   const delayLabel=delay==null?'':(Number(delay)>0?'Opóźnienie +'+Math.round(Number(delay)/60)+' min':Number(delay)<0?'Przed czasem '+Math.abs(Math.round(Number(delay)/60))+' min':'Punktualnie');
   const model=d.vehicleName||d.vehicleModel||d.vehicleTypeName||d.vehicleType||'';
   return '<article class="stop-board-vehicle"><div class="stop-board-route">Linia <b>'+safe(line)+'</b> <span>do</span> <strong>'+safe(direction)+'</strong></div>'+(model?'<div class="stop-board-model">'+safe(model)+'</div>':'')+'<div class="stop-board-info"><span>Czas rozkładowy</span><b>'+safe(time(theoretical||actual))+'</b></div><div class="stop-board-info"><span>Czas realny</span><b>'+safe(time(actual))+(fleet!=null&&fleet!==''?' <span class="stop-board-fleet">#'+safe(fleet)+'</span>':'')+'</b></div>'+(delayLabel?'<div class="stop-board-delay">'+safe(delayLabel)+'</div>':'')+'</article>';
  }).join('');
  box.innerHTML='<div class="stop-board-heading"><div><small>AKTUALNE ODJAZDY ZTM</small><h3>'+safe(stopName)+'</h3></div><span class="stop-board-live"><i></i> Na żywo</span></div><div class="stop-board-updated">Liczba odjazdów: '+rows.length+(data.lastUpdate?' · Aktualizacja: '+safe(data.lastUpdate):'')+'</div><div class="stop-board-list">'+cards+'</div>';
 }catch(error){box.innerHTML='<div class="stop-board-heading"><div><small>AKTUALNE ODJAZDY ZTM</small><h3>'+safe(stopName)+'</h3></div></div><div class="empty">Nie udało się pobrać odjazdów: '+safe(error.message)+'</div>';}
}
window.selectStopForBoard=selectStopForBoard;

let scheduleRoutes=[];
async function loadScheduleRoutes(force=false){
 const box=document.getElementById('routeSearchResults');if(!box)return;
 if(scheduleRoutes.length&&!force){filterScheduleLines();return;}
 box.innerHTML='<div class="empty">Pobieranie listy linii '+(window.transportieCity==='gdynia'?'ZKM':'ZTM')+'…</div>';
 try{const response=await fetch('/api/routes?city='+encodeURIComponent(window.transportieCity||'gdansk'));const data=await response.json();if(!response.ok)throw new Error(data.error||'Błąd listy linii');scheduleRoutes=Array.isArray(data.routes)?data.routes:[];if(!scheduleRoutes.length)throw new Error(data.error||('Źródło '+(window.transportieCity==='gdynia'?'ZKM':'ZTM')+' zwróciło pustą listę linii.'));filterScheduleLines();}
 catch(error){box.innerHTML='<div class="empty">Nie udało się pobrać listy linii '+(window.transportieCity==='gdynia'?'ZKM':'ZTM')+': '+safe(error.message)+'. Spróbuj ponownie.</div>';console.warn('Linie:',error);}
}
let scheduleAlerts=[];
async function loadScheduleAlerts(){try{const r=await fetch('/api/announcements');const d=await r.json();scheduleAlerts=Array.isArray(d.announcements)?d.announcements:[];if(scheduleRoutes.length)filterScheduleLines();}catch(e){scheduleAlerts=[];}}
function scheduleRouteHasAlert(route){const n=String(route.routeShortName||'').trim().toLowerCase();return scheduleAlerts.some(a=>Array.isArray(a.lineNumbers)?a.lineNumbers.some(x=>String(x).trim().toLowerCase()===n):String(a.lineNumbers||'').split(/[,;\\s]+/).some(x=>x.trim().toLowerCase()===n));}
function filterScheduleLines(){
 const box=document.getElementById('routeSearchResults');if(!box)return;
 const q=(document.getElementById('routeSearch')?.value||'').trim().toLowerCase();
 const matches=scheduleRoutes.filter(r=>normalizeSearchText(String(r.routeShortName||'')+' '+String(r.routeLongName||'')).includes(normalizeSearchText(q)));
 const trams=matches.filter(r=>/^(2|3|5|6|7|8|9|10|11|12)$/.test(String(r.routeShortName||''))).sort((a,b)=>Number(a.routeShortName)-Number(b.routeShortName));
 const buses=matches.filter(r=>!trams.includes(r)).sort((a,b)=>String(a.routeShortName||'').localeCompare(String(b.routeShortName||''),'pl',{numeric:true,sensitivity:'base'}));
 const group=(title,icon,items,tram)=>items.length?'<div class="schedule-line-group"><h3><span class="schedule-type-icon '+(tram?'tram':'')+'">'+icon+'</span>'+title+'</h3><div class="schedule-line-grid">'+items.map(r=>'<button type="button" class="schedule-line-button '+(scheduleRouteHasAlert(r)?'has-alert':'')+'" data-schedule-route="'+safe(r.routeId)+'">'+safe(r.routeShortName)+(scheduleRouteHasAlert(r)?'<small>Komunikat '+(window.transportieCity==='gdynia'?'ZKM':'ZTM')+'</small>':'')+'</button>').join('')+'</div></div>':'';
 box.innerHTML=group('Tramwaje','TRAM',trams,true)+group('Autobusy','BUS',buses,false);
 if(!box.innerHTML)box.innerHTML='<div class="empty">Nie znaleziono linii.</div>';
 // Bind directly after rendering so taps on iOS Safari always open the selected line.
 box.querySelectorAll('[data-schedule-route]').forEach(button=>{
  button.addEventListener('click',event=>{
   event.preventDefault();event.stopPropagation();
   const id=button.getAttribute('data-schedule-route');
   if(id)selectScheduleLine(id);
  },{passive:false});
 });
}
async function reloadSelectedScheduleDate(){if(window.selectedScheduleRouteId)await selectScheduleLine(window.selectedScheduleRouteId);}
let selectedScheduleStopGroups=[];
let selectedScheduleVariants=[];
let selectedScheduleRoute=null;
let selectedScheduleDateLabel='';
let selectedScheduleCourseCount=0;
let selectedScheduleVariantIndex=-1;
function setScheduleView(view){
 const toolbar=document.querySelector('#rozklady .schedule-toolbar');
 const lines=document.getElementById('routeSearchResults');
 const detail=document.getElementById('selectedLineSchedule');
 if(toolbar)toolbar.classList.toggle('schedule-view-hidden',view!=='lines');
 if(lines)lines.classList.toggle('schedule-view-hidden',view!=='lines');
 if(detail){detail.classList.toggle('schedule-view-hidden',view==='lines');detail.style.display=view==='lines'?'none':'block';}
}
function scheduleVariantLabel(variant){
 return 'Z: '+variant.from+' → DO: '+variant.to;
}
function renderSelectedScheduleVariants(filter=''){
 const box=document.getElementById('selectedLineSchedule');
 if(!box||!selectedScheduleRoute)return;
 setScheduleView('variants');
 const query=String(filter||'').trim().toLocaleLowerCase('pl');
 const matches=selectedScheduleVariants.map((variant,index)=>({variant,index}))
  .filter(({variant})=>!query||scheduleVariantLabel(variant).toLocaleLowerCase('pl').includes(query)||
   variant.stops.some(stop=>String(stop.name||'').toLocaleLowerCase('pl').includes(query)));
 const cards=matches.map(({variant,index})=>
  '<button type="button" class="schedule-direction-card schedule-variant-choice" data-schedule-variant="'+index+'">'+
   '<small>WARIANT TRASY</small><h4>'+safe(scheduleVariantLabel(variant))+'</h4>'+
   '<span>'+variant.stops.length+' przystanków · '+variant.courseCount+' kursów</span></button>'
 ).join('');
 box.innerHTML='<button type="button" class="schedule-back" onclick="closeSelectedSchedule()">← Wróć do listy linii</button>'+
  '<div class="schedule-line-title"><h3>Linia '+safe(selectedScheduleRoute.routeShortName)+'</h3><span class="schedule-date-label">Wybierz kierunek / wariant · '+safe(selectedScheduleDateLabel)+'</span></div>'+
  '<label class="schedule-variant-search-wrap" style="display:block;margin:12px 0 10px">'+
   '<span style="display:block;font-size:11px;font-weight:800;letter-spacing:.6px;color:var(--muted);margin:0 0 6px">WYSZUKAJ WARIANT LUB PRZYSTANEK</span>'+
   '<input id="scheduleVariantSearch" type="search" autocomplete="off" placeholder="Wpisz kierunek lub nazwę przystanku…" value="'+safe(filter)+'" style="width:100%;box-sizing:border-box;min-height:44px;padding:10px 13px;border:1px solid var(--line);border-radius:9px;background:var(--surface);color:var(--ink);font:inherit">'+
  '</label>'+
  '<div class="schedule-variant-results" style="display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:8px">'+
   (cards||'<div class="empty" style="grid-column:1/-1">'+(selectedScheduleVariants.length?'Brak wariantów pasujących do wyszukiwania.':'Brak wariantów w rozkładzie na wybrany dzień.')+'</div>')+
  '</div>';
 const search=box.querySelector('#scheduleVariantSearch');
 if(search)search.addEventListener('input',()=>{const value=search.value;const cursor=search.selectionStart;renderSelectedScheduleVariants(value);const next=box.querySelector('#scheduleVariantSearch');if(next){next.focus();next.setSelectionRange(cursor,cursor);}});
 box.querySelectorAll('[data-schedule-variant]').forEach(button=>button.addEventListener('click',()=>{
  const index=Number(button.getAttribute('data-schedule-variant'));
  if(selectedScheduleVariants[index]){selectedScheduleVariantIndex=index;renderSelectedScheduleStops();}
 }));
}
function scheduleStopIsOnDemand(stop,index,variant){
 // ZTM rule for Gdansk night buses: every intermediate stop is on-demand,
 // except the five named central/airport stops. Keep Gdynia on its own GTFS flags.
 const normalize=value=>String(value||'').normalize('NFD').replace(/\p{M}/gu,'').toLowerCase().replace(/[^a-z0-9]+/g,' ').trim();
 const city=normalize(window.transportieCity||'gdansk').replace(/\s+/g,'');
 const isGdansk=city!=='gdynia';
 const rawLine=selectedScheduleRoute?.routeShortName||
               selectedScheduleRoute?.route_short_name||
               selectedScheduleRoute?.shortName||'';
 const lineCode=String(rawLine).toUpperCase().replace(/[^A-Z0-9]/g,'');
 const gdanskNightLines=new Set(['N1','N2','N3','N4','N5','N6','N8','N9','N14','N16','N78','N89']);
 if(isGdansk&&gdanskNightLines.has(lineCode)){
  const name=normalize(stop?.name);
  const exceptions=['dworzec glowny','brama wyzynna','hucisko','wrzeszcz pkp','port lotniczy'];
  const isException=exceptions.some(item=>name===item||name.startsWith(item+' '));
  const firstStop=normalize(variant?.from);
  const lastStop=normalize(variant?.to);
  const isTerminal=index===0||index===variant.stops.length-1||
                   name===firstStop||name===lastStop;
  return !isTerminal&&!isException;
 }
 return !!stop?.onDemand;
}
function renderSelectedScheduleStops(){
 const box=document.getElementById('selectedLineSchedule');
 const variant=selectedScheduleVariants[selectedScheduleVariantIndex];
 if(!box||!selectedScheduleRoute||!variant)return;
 setScheduleView('stops');
 const stopsMarkup=variant.stops.map((stop,stopIndex)=>
  '<button type="button" class="schedule-stop-choice" data-schedule-stop-index="'+stopIndex+'">'+
   '<span class="schedule-stop-label">'+(stopIndex+1)+'. '+safe(stop.name)+'</span>'+
   (scheduleStopIsOnDemand(stop,stopIndex,variant)?'<small class="schedule-demand-mark">N/Ż</small>':'')+'</button>'
 ).join('');
 box.innerHTML='<button type="button" class="schedule-back" onclick="renderSelectedScheduleVariants()">← Wróć do wyboru wariantu</button>'+
  '<div class="schedule-line-title"><h3>Linia '+safe(selectedScheduleRoute.routeShortName)+'</h3><span class="schedule-date-label">'+safe(selectedScheduleDateLabel)+'</span></div>'+
  '<div class="schedule-variant-heading"><small>WYBRANY WARIANT</small><h4>'+safe(scheduleVariantLabel(variant))+'</h4></div>'+
  '<div class="schedule-stop-buttons schedule-stop-list">'+stopsMarkup+'</div>';
 box.querySelectorAll('[data-schedule-stop-index]').forEach(button=>button.addEventListener('click',()=>{
  const stop=variant.stops[Number(button.getAttribute('data-schedule-stop-index'))];
  if(stop)renderScheduleStopTimes(variant,stop);
 }));
}
function renderScheduleStopTimes(variant,stop){
 const box=document.getElementById('selectedLineSchedule');
 if(!box)return;
 const times=Array.from(new Set(stop.times)).map(value=>{
  const match=value.match(/^(\\d{1,2}):(\\d{2})/);
  return match?{hour:match[1].padStart(2,'0'),minute:match[2],sort:Number(match[1])*60+Number(match[2])}:null;
 }).filter(Boolean).sort((x,y)=>x.sort-y.sort);
 const hours=new Map();
 times.forEach(item=>{if(!hours.has(item.hour))hours.set(item.hour,[]);hours.get(item.hour).push(item.minute);});
 const minutesMarkup=[...hours.entries()].map(([hour,minutes])=>
  '<div class="schedule-hour-row"><strong class="schedule-hour">'+safe(hour)+'</strong><div class="schedule-minute-list">'+minutes.map(minute=>'<span class="schedule-minute">'+safe(minute)+'</span>').join('')+'</div></div>'
 ).join('');
 setScheduleView('times');
 box.innerHTML='<button type="button" class="schedule-back" onclick="renderSelectedScheduleStops()">← Wróć do listy przystanków</button>'+
  '<div class="schedule-line-title"><h3>Linia '+safe(selectedScheduleRoute?.routeShortName||'')+'</h3><span class="schedule-date-label">'+safe(selectedScheduleDateLabel)+'</span></div>'+
  '<div class="schedule-stop-minutes"><div class="schedule-stop-heading"><div><small>ROZKŁAD PRZYSTANKU</small><h4>'+safe(stop.name)+'</h4><span>'+safe(scheduleVariantLabel(variant))+'</span></div><b>'+times.length+' odjazdów</b></div>'+
  (times.length?'<div class="schedule-minute-board">'+minutesMarkup+'</div>':'<div class="empty">Brak godzin odjazdów dla tego przystanku w wybranym dniu.</div>')+'</div>';
}
async function selectScheduleLine(routeId){
 const route=scheduleRoutes.find(r=>String(r.routeId??r.route_id??r.id)===String(routeId));
 if(!route){console.warn('Nie znaleziono linii dla routeId:',routeId);return;}
 window.selectedScheduleRouteId=String(routeId);
 const box=document.getElementById('selectedLineSchedule');if(!box)return;
 document.querySelectorAll('.schedule-line-button').forEach(button=>button.classList.toggle('selected',button.getAttribute('data-schedule-route')===String(routeId)));
 const date=document.getElementById('scheduleDate')?.value||'';
 setScheduleView('variants');
 box.innerHTML='<div class="empty">Pobieranie wariantów linii '+safe(route.routeShortName)+'…</div>';
 try{
  const scheduleParams=new URLSearchParams();if(date)scheduleParams.set('date',date);scheduleParams.set('city',window.transportieCity||'gdansk');const response=await fetch('/api/line-schedule/'+encodeURIComponent(routeId)+'?'+scheduleParams.toString());
  const data=await response.json();
  if(!response.ok)throw new Error(data.error||'Błąd rozkładu');
  const courses=Array.isArray(data.courses)?data.courses:[];
  const variants=new Map();
  courses.forEach(course=>{
   const stops=Array.isArray(course.stops)?course.stops:[];
   if(!stops.length)return;
   const from=String(stops[0].name||'Początek trasy');
   const to=String(stops[stops.length-1].name||course.direction||'Koniec trasy');
   // A route variant is the complete ordered passenger-stop sequence,
   // not merely a pair of endpoints (different branches can share terminals).
   const key=stops.map(stop=>String(stop.stopId||stop.stop_id||stop.name||'').trim()).join('>');
   if(!variants.has(key))variants.set(key,{from,to,stops:new Map(),courseCount:0});
   const variant=variants.get(key);variant.courseCount++;
   stops.forEach((stop,index)=>{
    const name=String(stop.name||'Przystanek');
    const stopKey=String(stop.stopId||stop.stop_id||name);
    if(!variant.stops.has(stopKey))variant.stops.set(stopKey,{key:stopKey,name,sequence:Number(stop.sequence)||index,times:[],onDemand:false});
    const entry=variant.stops.get(stopKey);
    entry.sequence=Math.min(entry.sequence,Number(stop.sequence)||index);
    entry.onDemand=entry.onDemand||!!stop.onDemand||/n\\s*[\\/\\-]\\s*[żz]|na żądanie|na zadanie/i.test(String(stop.note||''));
    if(stop.time)entry.times.push(String(stop.time));
   });
  });
  selectedScheduleVariants=[...variants.values()].map(variant=>({
   from:variant.from,to:variant.to,courseCount:variant.courseCount,
   stops:[...variant.stops.values()].sort((x,y)=>x.sequence-y.sequence||x.name.localeCompare(y.name,'pl'))
  }));
  selectedScheduleStopGroups=[];
  selectedScheduleVariantIndex=-1;
  selectedScheduleRoute=route;
  selectedScheduleDateLabel=data.date||date||'dzisiaj';
  selectedScheduleCourseCount=courses.length;
  renderSelectedScheduleVariants();
  box.scrollIntoView({behavior:'smooth',block:'start'});
 }catch(error){
  selectedScheduleVariants=[];
  box.innerHTML='<button type="button" class="schedule-back" onclick="closeSelectedSchedule()">← Wróć do listy linii</button><div class="empty">Nie udało się pobrać rozkładu: '+safe(error.message)+'</div>';
  console.warn('Rozkład linii:',error);
 }
}
function closeSelectedSchedule(){window.selectedScheduleRouteId=null;selectedScheduleRoute=null;selectedScheduleStopGroups=[];selectedScheduleVariants=[];selectedScheduleVariantIndex=-1;const box=document.getElementById('selectedLineSchedule');if(box)box.innerHTML='';setScheduleView('lines');document.querySelectorAll('.schedule-line-button').forEach(b=>b.classList.remove('selected'));}
window.selectScheduleLine=selectScheduleLine;
const mapSearchInput=document.getElementById("mapVehicleSearch");if(mapSearchInput){mapSearchInput.addEventListener("focus",()=>document.body.classList.add("map-search-active"));mapSearchInput.addEventListener("blur",()=>{if(!mapSearchInput.value.trim())document.body.classList.remove("map-search-active");});}

function openVehicleSearch(){
 const navButton=[...document.querySelectorAll('nav button')].find(b=>(b.getAttribute('onclick')||'').includes("'wyszukiwarka'"));
 if(typeof showSection==='function') showSection('wyszukiwarka',navButton||null);
 setTimeout(()=>{const input=document.getElementById('mapVehicleSearch');if(input)input.focus();},180);
}
window.openVehicleSearch=openVehicleSearch;

function clearMapVehicleSearch(){const input=document.getElementById('mapVehicleSearch');if(input){input.value='';input.blur();}document.body.classList.remove('map-search-active');searchMapVehicles();}window.clearMapVehicleSearch=clearMapVehicleSearch;
function searchMapVehicles(){const input=document.getElementById('mapVehicleSearch'),box=document.getElementById('mapVehicleSearchResults');if(!input||!box)return;const raw=input.value.trim(),q=normalizeSearchText(raw.replace(/^#/,'')).replace(/\s+/g,'');if(!q){box.style.display='none';box.innerHTML='';return;}const matches=vehicles.filter(v=>{const fields=[v.vehicleCode,v.routeShortName,v.line,v.route,brigadeFor(v),v.vehicleService,v.destination,v.finalStop,v.headsign,v.direction];return fields.some(value=>normalizeSearchText(value).replace(/\s+/g,'').includes(q));}).slice(0,30);box.style.display='block';box.innerHTML=matches.length?matches.map(v=>'<button type="button" data-map-vehicle="'+safe(v.vehicleCode)+'" style="display:block;width:100%;text-align:left;padding:10px;border:0;border-top:1px solid var(--line);background:transparent;color:inherit"><b>🚌 #'+safe(v.vehicleCode)+'</b> · linia '+safe(v.routeShortName)+' · brygada '+safe(brigadeFor(v))+'<br><small>'+safe(v.destination||v.finalStop||v.headsign||v.direction||'Kierunek niedostępny')+' · opóźnienie: '+safe(formatDelaySeconds(v.delayInSeconds!=null?v.delayInSeconds:v.delay))+'</small></button>').join(''):'<div class="empty">Nie znaleziono aktywnych pojazdów GPS.</div>';}
function getWarsawClock(){return new Intl.DateTimeFormat('pl-PL',{timeZone:'Europe/Warsaw',hour:'2-digit',minute:'2-digit',hourCycle:'h23'}).format(new Date());}
setInterval(()=>{const now=getWarsawClock();document.querySelectorAll('[data-session-current-time]').forEach(node=>{node.textContent=now;});},1000);
function safe(value){return String(value==null?'—':value).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));}
function table(rows,emptyText){if(!rows.length)return '<div class="empty">'+safe(emptyText)+'</div>';return '<div class="table-wrap"><table><thead><tr><th>Tabor</th><th>Linia</th><th>Brygada</th><th>Przewoźnik</th><th>Akcja</th></tr></thead><tbody>'+rows.map(v=>'<tr><td><button type="button" class="departure-fleet" data-course-vehicle="'+safe(v.vehicleCode)+'">#'+safe(v.vehicleCode)+'</button></td><td><span class="tag">'+safe(v.routeShortName)+'</span></td><td>'+safe(brigadeFor(v))+'</td><td>'+safe(v.carrier)+'</td><td><button class="secondary" data-favorite="'+safe(v.vehicleCode)+'">☆ Ulubione</button></td></tr>').join('')+'</tbody></table></div>';}
let departedSessions=[];let departedCarrier='GAiT';let departedSessionsLoaded=false;let departedSessionsLoading=false;let departedSessionsLastAttempt=0;
async function loadDepartedSessions(force=false){
 if(window.transportieCity==='gdynia'){
  const box=document.getElementById('activeTable');
  const tabs=document.querySelector('#wyjechalo .departed-carrier-tabs');
  if(tabs)tabs.style.display='none';
  const rows=(Array.isArray(vehicles)?vehicles:[]).filter(v=>v.sourceCity==='gdynia');
  const q=(document.getElementById('fleetFilter')?.value||'').trim().toLowerCase();
  const filtered=rows.filter(v=>(String(v.vehicleCode||'')+' '+String(v.routeShortName||'')+' '+String(v.blockId||'')+' '+String(v.headsign||'')).toLowerCase().includes(q))
   .sort((a,b)=>String(a.routeShortName||'').localeCompare(String(b.routeShortName||''),'pl',{numeric:true})||String(a.vehicleCode||'').localeCompare(String(b.vehicleCode||''),undefined,{numeric:true}));
  if(box)box.innerHTML='<div class="small-note">Pojazdy aktualnie raportujące GPS · ZDiZ Gdynia. To podgląd na żywo, nie archiwum dzisiejszych wyjazdów.</div>'+
   (filtered.length?'<div class="departed-table-wrap"><table class="departed-table"><thead><tr><th>POJAZD</th><th>LINIA</th><th>BLOK GTFS</th><th>KIERUNEK</th></tr></thead><tbody>'+filtered.map(v=>'<tr><td><button type="button" class="departed-vehicle" data-departed-vehicle="'+safe(v.vehicleCode)+'">'+safe(v.vehicleCode)+'</button></td><td>'+safe(v.routeShortName||'—')+'</td><td>'+safe(v.blockId||'—')+'</td><td>'+safe(v.headsign||'—')+'</td></tr>').join('')+'</tbody></table></div>':'<div class="empty">Brak pojazdów Gdyni raportujących teraz pozycję GPS.</div>');
  return;
 }
 const carrierTabs=document.querySelector('#wyjechalo .departed-carrier-tabs');
 if(carrierTabs)carrierTabs.style.display='grid';
 if(departedSessionsLoading)return;
 if(departedSessionsLoaded&&!force){renderActiveTable();return;}
 if(!force&&Date.now()-departedSessionsLastAttempt<5000)return;
 departedSessionsLoading=true;departedSessionsLastAttempt=Date.now();
 const box=document.getElementById('activeTable');
 if(box)box.innerHTML='<div class="empty">Pobieranie dzisiejszych wyjazdów…</div>';
 try{
  const response=await fetch('/api/vehicle-sessions-all?refresh='+(force?'1':'0'),{cache:'no-store',headers:{'Accept':'application/json'}});
  const data=await response.json().catch(()=>({}));
  if(!response.ok)throw new Error(data.error||'Serwer zwrócił HTTP '+response.status);
  if(!Array.isArray(data.sessions))throw new Error('Serwer nie zwrócił listy wyjazdów.');
  departedSessions=data.sessions;departedSessionsLoaded=true;renderActiveTable();
  if(!departedSessions.length&&box)box.insertAdjacentHTML('beforeend','<div class="small-note" style="text-align:center;margin-top:8px">Brak wykrytych wyjazdów. Lista odświeży się automatycznie.</div>');
 }catch(error){
  departedSessionsLoaded=false;
  if(box)box.innerHTML='<div class="empty">Nie udało się pobrać wyjazdów: '+safe(error.message)+'<br><button type="button" class="secondary" style="margin-top:12px" onclick="loadDepartedSessions(true)">Spróbuj ponownie</button></div>';
 }finally{departedSessionsLoading=false;}
}
function renderActiveTable(){const box=document.getElementById('activeTable');if(!box)return;const q=(document.getElementById('fleetFilter')?.value||'').trim().toLowerCase();const rows=departedSessions.filter(row=>row.carrierGroup===departedCarrier&&(!q||(String(row.vehicleCode||'')+' '+String(row.duty||'')+' '+String(row.line||'')).toLowerCase().includes(q))).slice().sort((a,b)=>String(a.vehicleCode||'').localeCompare(String(b.vehicleCode||''),undefined,{numeric:true}));box.innerHTML=rows.length?'<div class="departed-table-wrap"><table class="departed-table"><thead><tr><th>POJAZD</th><th>BRYGADA</th><th colspan="2">GODZINY</th></tr><tr><th>NUMER POJAZDU</th><th></th><th>OD</th><th>DO</th></tr></thead><tbody>'+rows.map(row=>'<tr><td class="history-fleet"><button type="button" class="departed-vehicle" data-departed-vehicle="'+safe(row.vehicleCode)+'">'+safe(row.vehicleCode)+'</button></td><td>'+safe(row.duty||('Linia '+row.line))+'</td><td>'+safe(row.startedAt||'—')+'</td><td>'+safe(row.endedAt||'—')+'</td></tr>').join('')+'</tbody></table></div>':'<div class="empty">Brak zapisanych dzisiejszych wyjazdów dla '+safe(departedCarrier)+'. Lista uzupełnia się, gdy pojazdy zostaną wykryte w danych GPS ZTM.</div>';}
function getFavorites(){try{return JSON.parse(localStorage.getItem('transportie-favorites')||'[]');}catch(e){return [];}}
async function loadAccountFavorites(){const session=getSession();if(!session?.access_token)return;try{const data=await authRequest('/api/account/favorites',null,session.access_token);const remote=Array.isArray(data.favorites)?data.favorites:[];const local=getFavorites();const merged=[...new Set([...remote,...local].map(String).filter(Boolean))];localStorage.setItem('transportie-favorites',JSON.stringify(merged));if(merged.length!==remote.length||merged.some((v,i)=>v!==String(remote[i])))await authRequest('/api/account/favorites',{favorites:merged},session.access_token);renderFavorites();updateVehicleFavoriteButton();}catch(e){showAuthMessage('Nie udało się pobrać ulubionych z konta: '+e.message);}}
function saveFavorites(items){const normalized=[...new Set(items.map(String).filter(Boolean))];localStorage.setItem('transportie-favorites',JSON.stringify(normalized));const session=getSession();if(session?.access_token)authRequest('/api/account/favorites',{favorites:normalized},session.access_token).catch(e=>showAuthMessage('Nie udało się zapisać ulubionych: '+e.message));}
function addFavorite(){const input=document.getElementById('favoriteInput');const code=input.value.trim();if(!code)return;saveFavorites([...getFavorites(),code]);input.value='';renderFavorites();}
function toggleFavorite(code){if(!code)return;const list=getFavorites();saveFavorites(list.includes(String(code))?list.filter(x=>x!==String(code)):[...list,String(code)]);renderFavorites();}
function updateVehicleFavoriteButton(){const button=document.querySelector('.vehicle-favorite-toggle');if(!button)return;const code=String(selectedVehicleCode||'');const saved=!!code&&getFavorites().includes(code);button.textContent=saved?'★':'☆';button.setAttribute('aria-pressed',String(saved));button.setAttribute('aria-label',saved?'Usuń pojazd z ulubionych':'Dodaj pojazd do ulubionych');button.title=saved?'Usuń z ulubionych':'Dodaj do ulubionych';}
function toggleSelectedVehicleFavorite(){if(!selectedVehicleCode)return;toggleFavorite(String(selectedVehicleCode));updateVehicleFavoriteButton();}
window.toggleSelectedVehicleFavorite=toggleSelectedVehicleFavorite;

function renderFavorites(){const list=getFavorites();const rows=list.map(code=>{const v=vehicles.find(x=>String(x.vehicleCode)===String(code));return '<tr><td><button type="button" class="departure-fleet" data-favorite-vehicle="'+safe(code)+'">#'+safe(code)+'</button></td><td>'+safe(v?.routeShortName||'Poza aktualnym GPS')+'</td><td><button class="secondary" data-favorite="'+safe(code)+'">Usuń</button></td></tr>';}).join('');document.getElementById('favoritesTable').innerHTML=list.length?'<div class="table-wrap"><table><thead><tr><th>Tabor</th><th>Linia</th><th></th></tr></thead><tbody>'+rows+'</tbody></table></div>':'<div class="empty">Nie masz jeszcze ulubionych pojazdów. Dodaj pierwszy numer powyżej.</div>';}
let selectedVehicleHistoryLine=null;
async function loadVehicleLines(force=false){
 const box=document.getElementById('lineResults');if(!box)return;
 if(!scheduleRoutes.length||force)await loadScheduleRoutes(force);
 renderVehicleLines();
}
function renderVehicleLines(){
 const box=document.getElementById('lineResults'),input=document.getElementById('lineSearch');if(!box)return;
 if(selectedVehicleHistoryLine!==null){loadVehicleSessions(selectedVehicleHistoryLine);return;}
 const q=normalizeSearchText(input?.value||'');
 const rows=scheduleRoutes.filter(r=>!q||normalizeSearchText(String(r.routeShortName||'')).includes(q))
  .slice().sort((a,b)=>String(a.routeShortName||'').localeCompare(String(b.routeShortName||''),undefined,{numeric:true}));
 box.innerHTML=rows.length?'<div class="vehicle-line-grid">'+rows.map(r=>'<button type="button" class="vehicle-line-choice" data-line="'+safe(r.routeShortName)+'" data-vehicle-history-line="'+safe(r.routeShortName)+'"><b>'+safe(r.routeShortName)+'</b></button>').join('')+'</div>':'<div class="empty">Nie znaleziono linii.</div>';
}
async function loadVehicleSessions(line){
 const box=document.getElementById('lineResults');if(!box)return;
 if(window.transportieCity==='gdynia'){
  const rows=vehicles.filter(v=>String(v.routeShortName||'')===String(line));
  box.innerHTML='<div class="vehicle-history-heading"><button type="button" class="vehicle-lines-back" data-vehicle-lines-back>← WSZYSTKIE LINIE</button><h3>Linia '+safe(line)+'</h3><span>GPS na żywo</span></div>'+
   (rows.length?'<div class="vehicle-history-table-wrap"><table class="vehicle-history-table"><thead><tr><th>POJAZD</th><th>LINIA</th><th>KIERUNEK</th></tr></thead><tbody>'+rows.map(v=>'<tr><td><button type="button" data-departed-vehicle="'+safe(v.vehicleCode)+'">#'+safe(v.vehicleCode)+'</button></td><td>'+safe(v.routeShortName)+'</td><td>'+safe(v.headsign||'—')+'</td></tr>').join('')+'</tbody></table></div>':'<div class="empty">Brak aktywnych pojazdów tej linii w ostatnim odczycie GPS.</div>');
  return;
 }
 box.innerHTML='<div class="empty">Pobieranie historii pojazdów linii '+safe(line)+'…</div>';
 try{
  const response=await fetch('/api/vehicle-sessions?line='+encodeURIComponent(line),{cache:'no-store'});
  const data=await response.json();if(!response.ok)throw new Error(data.error||'Błąd historii pojazdów');
  if(selectedVehicleHistoryLine!==line)return;
  const rows=Array.isArray(data.sessions)?data.sessions:[];
  box.innerHTML='<div class="vehicle-history-heading"><button type="button" class="vehicle-lines-back" data-vehicle-lines-back>← WSZYSTKIE LINIE</button><h3>Linia '+safe(line)+'</h3><span>'+safe(data.date||'dzisiaj')+'</span></div>'+
   '<div class="vehicle-history-table-wrap">'+(rows.length?'<table class="vehicle-history-table"><thead><tr><th colspan="2">POJAZD</th><th colspan="2">GODZINY</th></tr><tr><th>NUMER POJAZDU</th><th>BRYGADA</th><th>OD</th><th>DO</th></tr></thead><tbody>'+rows.map(row=>'<tr><td class="history-fleet">'+safe(row.vehicleCode)+'</td><td class="history-duty">'+safe(row.duty||('Linia '+line))+'</td><td>'+safe(row.startedAt||'—')+'</td><td>'+safe(row.lastSeenAt||row.endedAt||'—')+'</td></tr>').join('')+'</tbody></table>':'<div class="empty">Brak zapisanych pojazdów na tej linii dzisiaj. Historia pojawi się, gdy GPS ZTM wykryje pojazdy.</div>')+'</div>'+
   '<p class="small-note history-explanation">Godzina „OD” oznacza pierwsze wykrycie pojazdu w danych GPS ZTM. Godzina „DO” oznacza czas ostatniego odebranego sygnału GPS pojazdu.</p>';
 }catch(error){box.innerHTML='<div class="empty">Nie udało się pobrać historii: '+safe(error.message)+'</div>';}
}
// Odświeżaj historię wybranej linii, także po wylogowaniu pojazdu z GPS.
setInterval(()=>{const panel=document.getElementById('linia');if(panel&&panel.classList.contains('active')&&selectedVehicleHistoryLine!==null)loadVehicleSessions(selectedVehicleHistoryLine);},30000);
function filterLine(){selectedVehicleHistoryLine=null;renderVehicleLines();}
window.addFavorite=addFavorite;window.toggleFavorite=toggleFavorite;window.filterLine=filterLine;window.renderVehicleLines=renderVehicleLines;window.renderActiveTable=renderActiveTable;window.saveLabelSettings=saveLabelSettings;
document.addEventListener('click',function(event){const carrierTab=event.target.closest('[data-departed-carrier]');if(carrierTab){departedCarrier=carrierTab.getAttribute('data-departed-carrier');document.querySelectorAll('[data-departed-carrier]').forEach(button=>{const active=button===carrierTab;button.classList.toggle('active',active);button.setAttribute('aria-selected',String(active));});renderActiveTable();return;}const departedVehicle=event.target.closest('[data-departed-vehicle]');if(departedVehicle){const code=departedVehicle.getAttribute('data-departed-vehicle');const vehicle=vehicles.find(item=>String(item.vehicleCode||'')===String(code));if(vehicle&&map&&Number.isFinite(Number(vehicle.lat))&&Number.isFinite(Number(vehicle.lon))){showSection('mapa',document.querySelector('nav button'));map.setView([Number(vehicle.lat),Number(vehicle.lon)],17);if(markers[String(code)])openVehicleDetails(vehicle);}return;}const favoriteVehicle=event.target.closest('[data-favorite-vehicle]');if(favoriteVehicle){const code=favoriteVehicle.getAttribute('data-favorite-vehicle');const vehicle=vehicles.find(item=>String(item.vehicleCode||'')===String(code));if(vehicle&&map&&Number.isFinite(Number(vehicle.lat))&&Number.isFinite(Number(vehicle.lon))){const mapButton=[...document.querySelectorAll('nav button')].find(b=>(b.getAttribute('onclick')||'').includes("'mapa'"));showSection('mapa',mapButton||null);map.setView([Number(vehicle.lat),Number(vehicle.lon)],17);const marker=markers[String(code)];if(marker)openVehicleDetails(vehicle);}else{favoriteVehicle.title='Ten pojazd nie raportuje teraz pozycji GPS.';}return;}const historyLine=event.target.closest('[data-vehicle-history-line]');if(historyLine){selectedVehicleHistoryLine=historyLine.getAttribute('data-vehicle-history-line');loadVehicleSessions(selectedVehicleHistoryLine);return;}if(event.target.closest('[data-vehicle-lines-back]')){selectedVehicleHistoryLine=null;renderVehicleLines();return;}const courseLink=event.target.closest('[data-course-vehicle]');if(courseLink){const code=courseLink.getAttribute('data-course-vehicle');const vehicle=vehicles.find(item=>String(item.vehicleCode||'')===String(code));if(vehicle&&map&&Number.isFinite(Number(vehicle.lat))&&Number.isFinite(Number(vehicle.lon))){closeStopDepartures();showSection('mapa',document.querySelector('nav button'));map.setView([Number(vehicle.lat),Number(vehicle.lon)],17);if(markers[String(code)])openVehicleDetails(vehicle);}else{courseLink.title='Ten pojazd nie raportuje teraz pozycji GPS.';}return;}const fleetLink=event.target.closest('[data-departure-vehicle]');if(fleetLink){const code=fleetLink.getAttribute('data-departure-vehicle');const vehicle=vehicles.find(item=>String(item.vehicleCode||'')===String(code));if(vehicle&&map&&Number.isFinite(Number(vehicle.lat))&&Number.isFinite(Number(vehicle.lon))){closeStopDepartures();showSection('mapa',document.querySelector('nav button'));map.setView([Number(vehicle.lat),Number(vehicle.lon)],17);const vehicleMarker=markers[String(code)];if(vehicleMarker)openVehicleDetails(vehicle);}else{fleetLink.title='Ten pojazd nie raportuje teraz pozycji GPS.';}return;}const button=event.target.closest('[data-favorite]');if(button)toggleFavorite(button.getAttribute('data-favorite'));const stopButton=event.target.closest('[data-stop-departures]');if(stopButton)showStopDepartures(stopButton.getAttribute('data-stop-departures'),stopButton.getAttribute('data-stop-name'));const stopChoice=event.target.closest('[data-stop-select]');if(stopChoice)showStopDepartures(stopChoice.getAttribute('data-stop-select'),stopChoice.getAttribute('data-stop-name'));const scheduleChoice=event.target.closest('[data-schedule-route]');if(scheduleChoice)selectScheduleLine(scheduleChoice.getAttribute('data-schedule-route'));const vehicleChoice=event.target.closest('[data-map-vehicle]');if(vehicleChoice){const id=vehicleChoice.getAttribute('data-map-vehicle'),v=vehicles.find(item=>String(item.vehicleCode||'')===id);if(v&&map&&Number.isFinite(Number(v.lat))&&Number.isFinite(Number(v.lon))){showSection('mapa',document.querySelector('nav button'));requestAnimationFrame(()=>{map.invalidateSize();map.setView([Number(v.lat),Number(v.lon)],17);openVehicleDetails(v);});}const box=document.getElementById('mapVehicleSearchResults'),input=document.getElementById('mapVehicleSearch');if(box)box.style.display='none';if(input)input.value=v?(String(v.vehicleCode||'')+' · linia '+String(v.routeShortName||'')):id;}});
function setGpsConnectionStatus(state){const badge=document.getElementById("gpsConnectionStatus");if(!badge)return;badge.classList.remove("is-connecting","is-connected","is-disconnected");badge.classList.add(state==="connected"?"is-connected":state==="disconnected"?"is-disconnected":"is-connecting");const label=badge.querySelector("span");if(label)label.textContent=state==="connected"?"GPS połączony":state==="disconnected"?"GPS rozłączony":"Łączenie GPS…";}
async function updateVehicles(){
 if(vehiclesUpdateInFlight){window.__vehiclesReloadPending=true;return;}
 if(document.hidden)return;
 const requestedCity=window.transportieCity;
 vehiclesUpdateInFlight=true;
 try{
  setGpsConnectionStatus("connecting");
  const response=await fetch('/api/live?city='+encodeURIComponent(requestedCity||'gdansk'),{cache:'no-store',signal:AbortSignal.timeout(45000)});
  const data=await response.json().catch(()=>({error:'Serwer zwrócił nieprawidłową odpowiedź JSON.'}));
  if(requestedCity!==window.transportieCity)return;
  if(!response.ok||data.error)throw new Error(data.error||('Błąd API GPS ('+response.status+')'));
  vehicles=Array.isArray(data.vehicles)?data.vehicles:[];
  setGpsConnectionStatus("connected");
  document.getElementById('connection').textContent='GPS aktywny';
  document.getElementById('vehicleCountSettings').textContent='Widoczne pojazdy: '+vehicles.length;
  document.getElementById('lastUpdateSettings').textContent='Ostatnia aktualizacja: '+(data.lastUpdate||'brak danych');
  document.getElementById('dataStatus').textContent='Połączenie z danymi: aktywne';
  const active=new Set();
  for(const v of vehicles){
   const id=String(v.vehicleCode||''),lat=Number(v.lat),lon=Number(v.lon);
   if(!id||!Number.isFinite(lat)||!Number.isFinite(lon))continue;
   active.add(id);
   if(!map)continue;
   const icon=vehicleIcon(v);
   if(markers[id]){
    const marker=markers[id],pos=marker.getLatLng();marker._transportieVehicle=v;
    if(Math.abs(pos.lat-lat)>0.00001||Math.abs(pos.lng-lon)>0.00001)marker.setLatLng([lat,lon]);
    const nextIcon=icon.options&&icon.options.html||'';
    if(marker._transportieIconHtml!==nextIcon){marker.setIcon(icon);marker._transportieIconHtml=nextIcon;}
    if(selectedVehicleCode===id)updateVehicleDetailsLive(v);
   }else{
    const marker=L.marker([lat,lon],{icon:icon}).addTo(map);marker._transportieVehicle=v;marker.on('click',()=>openVehicleDetails(marker._transportieVehicle));
    marker._transportieIconHtml=icon.options&&icon.options.html||'';
    
    markers[id]=marker;
   }
  }
  if(map)Object.keys(markers).forEach(id=>{if(!active.has(id)){map.removeLayer(markers[id]);delete markers[id];}});
  if(document.getElementById('wyjechalo').classList.contains('active'))loadDepartedSessions(true);
  if(document.getElementById('linia')?.classList.contains('active')){if(selectedVehicleHistoryLine!==null)loadVehicleSessions(selectedVehicleHistoryLine);else renderVehicleLines();}
  if(document.getElementById('mapVehicleSearch')?.value.trim())searchMapVehicles();
  if(document.getElementById('ulubione').classList.contains('active'))renderFavorites();
 }catch(error){
  setGpsConnectionStatus("disconnected");
  document.getElementById('connection').textContent='Brak połączenia GPS';
  document.getElementById('vehicleCountSettings').textContent='Widoczne pojazdy: —';
  document.getElementById('lastUpdateSettings').textContent='Ostatnia aktualizacja: —';
  document.getElementById('dataStatus').textContent='GPS: '+String(error&&error.message||'błąd połączenia').slice(0,180);
 }finally{vehiclesUpdateInFlight=false;if(window.__vehiclesReloadPending){window.__vehiclesReloadPending=false;updateVehicles();}}
}
const summary=document.getElementById('mapLabelSummary');if(summary)summary.textContent='Etykiety: '+([labelSettings.line?'Linia':null,labelSettings.brigade?'Brygada':null,labelSettings.fleet?'Tabor':null].filter(Boolean).join(' · ')||'wyłączone');
updateVehicles();if(map)loadStops();refreshAccount();setInterval(updateVehicles,15000);document.addEventListener('visibilitychange',()=>{if(!document.hidden)updateVehicles();});
</script>
</body>
</html>
"""


def _scheduled_duty_start(vehicle):
    """Read the scheduled ZTM duty/trip start, not the server's first GPS observation."""
    value = vehicle.get("scheduledTripStartTime")
    if value is None or value == "":
        return None
    zone = ZoneInfo("Europe/Warsaw")
    if isinstance(value, (int, float)):
        try:
            return datetime.fromtimestamp(float(value), zone).strftime("%H:%M")
        except (ValueError, OverflowError, OSError):
            return None
    value = str(value).strip()
    # ZTM may provide a time-only value or a full ISO date/time.
    if len(value) >= 5 and value[0:2].isdigit() and value[2] == ":" and value[3:5].isdigit():
        return value[:5]
    try:
        parsed = datetime.fromisoformat(value.replace("Z", "+00:00"))
    except ValueError:
        parsed = None
        for pattern in ("%Y-%m-%d %H:%M:%S", "%Y-%m-%d %H:%M", "%d.%m.%Y %H:%M"):
            try:
                parsed = datetime.strptime(value, pattern)
                break
            except ValueError:
                continue
    if parsed is None:
        return None
    if parsed.tzinfo is None:
        parsed = parsed.replace(tzinfo=zone)
    return parsed.astimezone(zone).strftime("%H:%M")


def _vehicle_carrier_name(info):
    """Read operator metadata despite inconsistent/nested ZTM fleet field names."""
    if not isinstance(info, dict):
        return ""
    aliases = {
        "carrier", "carrirer", "carriername", "operator", "operatorname",
        "carrier_name", "operator_name", "company", "companyname",
        "przewoznik", "nazwa_przewoznika", "operator_przewoznik",
        "operatorprzewoznik", "przewoznikname", "operatorfullname",
        "company_name", "operator_full_name", "carrier_full_name",
        "owner", "operator_description", "carrier_description",
    }

    def normalize(value):
        return re.sub(
            r"[^a-z0-9]+", "",
            unicodedata.normalize("NFKD", str(value).casefold()).encode("ascii", "ignore").decode("ascii")
        )

    wanted = {normalize(item) for item in aliases}
    queue = [info]
    while queue:
        node = queue.pop(0)
        if isinstance(node, dict):
            for key, value in node.items():
                key_norm = normalize(key)
                looks_like_operator = (
                    key_norm in wanted
                    or any(token in key_norm for token in ("carrier", "operator", "przewoznik", "company"))
                )
                if looks_like_operator:
                    if isinstance(value, dict):
                        value = (value.get("name") or value.get("Name") or
                                 value.get("shortName") or value.get("description") or
                                 value.get("value"))
                    if isinstance(value, (str, int)) and str(value).strip().casefold() not in (
                        "", "—", "-", "brak", "unknown", "null", "none", "n/a"
                    ):
                        return str(value).strip()
                if isinstance(value, (dict, list)):
                    queue.append(value)
        elif isinstance(node, list):
            queue.extend(value for value in node if isinstance(value, (dict, list)))
    return ""


def _classify_ztm_operator(carrier, line=""):
    """Classify only from the official fleet operator name, never from an ambiguous public line number."""
    normalized = re.sub(r"[^a-z0-9]+", "", unicodedata.normalize("NFKD", str(carrier or "").casefold()).encode("ascii", "ignore").decode("ascii"))
    if not normalized:
        return ""
    if "relobus" in normalized:
        return "Relobus"
    if "gait" in normalized or "gdanskieautobusy" in normalized:
        return "GAiT"
    if (
        "pks" in normalized
        or ("komunikacjasamochodowa" in normalized and "gdansk" in normalized)
        or ("przedsiebiorstwokomunikacji" in normalized and "gdansk" in normalized)
    ):
        return "PKS Gdańsk"
    return ""


async def _load_persisted_vehicle_sessions():
    """Restore today's duty history from Supabase after a Render restart."""
    global _vehicle_sessions, _vehicle_active_sessions, _vehicle_sessions_day, _vehicle_sessions_restored_day
    if not SUPABASE_URL or not SUPABASE_SERVICE_ROLE_KEY:
        return
    today = datetime.now(ZoneInfo("Europe/Warsaw")).strftime("%Y-%m-%d")
    if _vehicle_sessions_restored_day == today:
        return
    headers = {
        "apikey": SUPABASE_SERVICE_ROLE_KEY,
        "Authorization": "Bearer " + SUPABASE_SERVICE_ROLE_KEY,
        "Accept": "application/json",
    }
    try:
        async with httpx.AsyncClient(timeout=8) as client:
            response = await client.get(
                SUPABASE_URL + "/rest/v1/transportie_vehicle_sessions",
                params={"select": "*", "service_date": "eq." + today, "limit": "3000"},
                headers=headers,
            )
        if response.status_code == 404:
            print("[VEHICLE-SESSIONS] brak tabeli transportie_vehicle_sessions; zastosuj migrację SQL z repozytorium")
            return
        response.raise_for_status()
        records = response.json()
        restored = {}
        active = {}
        for item in records if isinstance(records, list) else []:
            key = (str(item.get("vehicle_code") or ""), str(item.get("line") or ""),
                   str(item.get("vehicle_service") or ""))
            if not key[0] or not key[1]:
                continue
            row = {
                "vehicleCode": key[0], "line": key[1], "duty": item.get("duty") or "",
                "routeId": str(item.get("route_id") or ""), "vehicleService": key[2],
                "carrier": item.get("carrier") or "", "startedAt": item.get("started_at"),
                "scheduledStartFromZtm": bool(item.get("started_from_ztm")),
                "lastSeenAt": item.get("last_seen_at"), "endedAt": item.get("ended_at"),
                "active": bool(item.get("active")),
            }
            restored[key] = row
            if row["active"]:
                active[key[0]] = key
        _vehicle_sessions.update(restored)
        _vehicle_active_sessions.update(active)
        _vehicle_sessions_day = today
        _vehicle_sessions_restored_day = today
    except Exception as error:
        print("[VEHICLE-SESSIONS] restore failed: " + str(error)[:160])


async def _persist_vehicle_sessions():
    """Upsert today's observed duties; safe to call after each successful GPS refresh."""
    if not SUPABASE_URL or not SUPABASE_SERVICE_ROLE_KEY or not _vehicle_sessions:
        return
    today = datetime.now(ZoneInfo("Europe/Warsaw")).strftime("%Y-%m-%d")
    headers = {
        "apikey": SUPABASE_SERVICE_ROLE_KEY,
        "Authorization": "Bearer " + SUPABASE_SERVICE_ROLE_KEY,
        "Content-Type": "application/json",
        "Prefer": "resolution=merge-duplicates,return=minimal",
    }
    payload = []
    for key, row in _vehicle_sessions.items():
        payload.append({
            "session_key": "|".join((today, str(row.get("vehicleCode") or ""),
                                      str(row.get("line") or ""), str(row.get("vehicleService") or ""))),
            "service_date": today,
            "vehicle_code": str(row.get("vehicleCode") or ""),
            "line": str(row.get("line") or ""),
            "duty": str(row.get("duty") or ""),
            "route_id": str(row.get("routeId") or ""),
            "vehicle_service": str(row.get("vehicleService") or ""),
            "carrier": str(row.get("carrier") or ""),
            "started_at": row.get("startedAt"),
            "started_from_ztm": bool(row.get("scheduledStartFromZtm")),
            "last_seen_at": row.get("lastSeenAt"),
            "ended_at": row.get("endedAt"),
            "active": bool(row.get("active")),
        })
    try:
        async with httpx.AsyncClient(timeout=8) as client:
            response = await client.post(
                SUPABASE_URL + "/rest/v1/transportie_vehicle_sessions",
                params={"on_conflict": "session_key"},
                headers=headers,
                json=payload,
            )
        if response.status_code == 404:
            print("[VEHICLE-SESSIONS] brak tabeli transportie_vehicle_sessions; zastosuj migrację SQL z repozytorium")
            return
        response.raise_for_status()
    except Exception as error:
        print("[VEHICLE-SESSIONS] persist failed: " + str(error)[:160])


def _record_vehicle_sessions(vehicles):
    """Record ZTM scheduled duty start and last GPS observations for each vehicle."""
    global _vehicle_sessions, _vehicle_active_sessions, _vehicle_sessions_day
    now = datetime.now(ZoneInfo("Europe/Warsaw"))
    today = now.strftime("%Y-%m-%d")
    clock = now.strftime("%H:%M")
    if _vehicle_sessions_day != today:
        _vehicle_sessions = {}
        _vehicle_active_sessions = {}
        _vehicle_sessions_day = today
    seen = set()
    for vehicle in vehicles:
        code = str(vehicle.get("vehicleCode") or "").strip()
        line = str(vehicle.get("routeShortName") or "").strip()
        if not code or not line:
            continue
        service = str(vehicle.get("vehicleService") or "").strip()
        duty = service if service.startswith(line + "-") else (line + "-" + service[-2:] if service else "Linia " + line)
        key = (code, line, service)
        seen.add(key)
        scheduled_start = _scheduled_duty_start(vehicle)
        previous_key = _vehicle_active_sessions.get(code)
        if previous_key and previous_key != key:
            previous = _vehicle_sessions.get(previous_key)
            if previous and previous.get("active"):
                previous["active"] = False
                previous["endedAt"] = previous.get("lastSeenAt") or clock
        record = _vehicle_sessions.get(key)
        if not record:
            record = {"vehicleCode": code, "line": line, "duty": duty,
                      "routeId": str(vehicle.get("routeId") or ""),
                      "vehicleService": service,
                      "carrier": str(vehicle.get("carrier") or "").strip(),
                      "startedAt": scheduled_start,
                      "scheduledStartFromZtm": bool(scheduled_start),
                      "lastSeenAt": clock, "endedAt": None, "active": True}
            _vehicle_sessions[key] = record
        else:
            # Keep the earliest scheduled start seen for this duty; the ZTM field can
            # change when the vehicle moves on to its next trip during the same duty.
            if scheduled_start and (
                not record.get("scheduledStartFromZtm")
                or scheduled_start < (record.get("startedAt") or "99:99")
            ):
                record["startedAt"] = scheduled_start
                record["scheduledStartFromZtm"] = True
            if vehicle.get("carrier"):
                record["carrier"] = str(vehicle.get("carrier")).strip()
            record["lastSeenAt"] = clock
            record["active"] = True
            record["endedAt"] = None
        _vehicle_active_sessions[code] = key
    for code, key in list(_vehicle_active_sessions.items()):
        if key in seen:
            continue
        record = _vehicle_sessions.get(key)
        if not record or not record.get("active"):
            _vehicle_active_sessions.pop(code, None)
            continue
        try:
            last_seen = datetime.strptime(today + " " + record["lastSeenAt"], "%Y-%m-%d %H:%M").replace(tzinfo=ZoneInfo("Europe/Warsaw"))
            if (now - last_seen).total_seconds() >= 180:
                record["active"] = False
                record["endedAt"] = record.get("lastSeenAt")
                _vehicle_active_sessions.pop(code, None)
        except (KeyError, ValueError):
            record["active"] = False
            record["endedAt"] = record.get("lastSeenAt")
            _vehicle_active_sessions.pop(code, None)


@app.get("/api/vehicle-sessions")
async def get_vehicle_sessions(line: str = ""):
    """Return vehicle sessions with the official first departure of each ZTM duty."""
    today = datetime.now(ZoneInfo("Europe/Warsaw")).strftime("%Y-%m-%d")
    rows = [dict(row) for row in _vehicle_sessions.values()
            if str(row.get("line")) == str(line).strip()]
    route_ids = sorted({str(row.get("routeId") or "") for row in rows if row.get("routeId")})
    schedules = {}
    schedule_semaphore = asyncio.Semaphore(8)
    async def load_session_route_schedule(route_id, client):
        key = today + ":" + route_id
        cached = _stop_times_cache.get(key)
        if cached and time.time() - cached.get("loaded_at", 0) <= 1800:
            return route_id, cached.get("records", [])
        async with schedule_semaphore:
            cached = _stop_times_cache.get(key)
            if cached and time.time() - cached.get("loaded_at", 0) <= 1800:
                return route_id, cached.get("records", [])
            try:
                response = await client.get(
                    "https://ckan2.multimediagdansk.pl/stopTimes",
                    params={"date": today, "routeId": route_id},
                    timeout=httpx.Timeout(12.0, connect=4.0))
                response.raise_for_status()
                raw = response.json()
                records = raw if isinstance(raw, list) else []
                if isinstance(raw, dict):
                    records = (raw.get("stopTimes") or raw.get("stop_times") or
                               raw.get("results") or raw.get("data") or [])
                    if isinstance(records, dict):
                        records = (records.get("stopTimes") or records.get("stop_times") or
                                   records.get("results") or [])
                    if not records:
                        for value in raw.values():
                            if isinstance(value, dict):
                                records = (value.get("stopTimes") or value.get("stop_times") or
                                           value.get("results") or [])
                                if records:
                                    break
                _store_stop_times_cache(key, records)
                cached = _stop_times_cache.get(key)
                return route_id, cached.get("records", []) if cached else []
            except Exception as error:
                print("[VEHICLE-SESSIONS] timetable " + route_id + " failed: " + str(error)[:120])
                return route_id, cached.get("records", []) if cached else []
    try:
        async with httpx.AsyncClient(timeout=httpx.Timeout(14.0, connect=5.0), follow_redirects=True) as client:
            loaded = await asyncio.gather(
                *(load_session_route_schedule(route_id, client) for route_id in route_ids)
            )
            schedules = dict(loaded)
    except Exception as error:
        print("[VEHICLE-SESSIONS] timetable lookup failed: " + str(error)[:160])

    def minutes(value):
        if value is None:
            return None
        match = __import__("re").search(r"(\d{1,2}):(\d{2})(?::\d{2})?", str(value).strip())
        if not match:
            return None
        hour, minute = int(match.group(1)), int(match.group(2))
        return hour * 60 + minute if hour <= 47 and minute <= 59 else None

    for row in rows:
        service = str(row.get("vehicleService") or "").strip()
        route_id = str(row.get("routeId") or "")
        starts = []
        for item in schedules.get(route_id, []):
            if not isinstance(item, dict):
                continue
            item_service = str(item.get("busServiceName") or item.get("bus_service_name") or
                               item.get("vehicleService") or item.get("vehicle_service") or "").strip()
            if item_service != service:
                continue
            try:
                sequence = int(float(item.get("stopSequence", item.get("stop_sequence", 0)) or 0))
            except (TypeError, ValueError):
                sequence = 0
            value = (item.get("departureTime") or item.get("departure_time") or
                     item.get("arrivalTime") or item.get("arrival_time"))
            parsed = minutes(value)
            if parsed is not None:
                starts.append((sequence, parsed))
        if starts:
            first_sequence = min(item[0] for item in starts)
            first_time = min(item[1] for item in starts if item[0] == first_sequence)
            row["startedAt"] = "{:02d}:{:02d}".format(first_time // 60, first_time % 60)
            row["scheduledStartFromZtm"] = True
        else:
            row["startedAt"] = "—"
            row["scheduledStartFromZtm"] = False

    def sort_key(row):
        # Sort by brigade number first (e.g. 12-01, 12-02 ... 12-08),
        # not by GPS login/start time or fleet number.
        import re
        duty = str(row.get("duty") or row.get("vehicleService") or "")
        brigade_parts = re.findall(r"\d+", duty)
        brigade = int(brigade_parts[-1]) if len(brigade_parts) >= 2 else 99999
        start = minutes(row.get("startedAt"))
        digits = re.sub(r"\D", "", str(row.get("vehicleCode") or ""))
        return (brigade, start if start is not None else 99999,
                int(digits or 0), str(row.get("vehicleCode") or ""))

    rows.sort(key=sort_key)
    return {"date": today, "line": line, "sessions": rows, "source": "ZTM stopTimes + GPS"}


@app.get("/api/vehicle-sessions-all")
async def get_all_vehicle_sessions():
    """Return today's ZTM vehicle duties with scheduled first departure and final arrival.

    Refresh the official ZTM GPS feed before reading the in-memory duty history.
    This makes the panel populate on its first visit instead of requiring the map
    panel to have been opened first.
    """
    global _vehicle_sessions_all_response_cache, _vehicle_sessions_all_response_loaded_at
    today = datetime.now(ZoneInfo("Europe/Warsaw")).strftime("%Y-%m-%d")
    now = time.time()
    if (_vehicle_sessions_all_response_cache is not None
            and now - _vehicle_sessions_all_response_loaded_at < 15):
        return {**_vehicle_sessions_all_response_cache, "cached": True}

    # Refresh the fleet directory before GPS so operator names are available
    # even when this is the first panel opened after a worker restart.
    global _vehicle_db, _vehicle_db_loaded_at
    if not _vehicle_db or time.time() - _vehicle_db_loaded_at > 3600:
        try:
            headers = {"Accept": "application/json",
                       "User-Agent": "Transportie/1.0 (ZTM Gdansk fleet database)"}
            async with httpx.AsyncClient(
                timeout=httpx.Timeout(9.0, connect=4.0),
                follow_redirects=True, headers=headers
            ) as client:
                fleet_response = await client.get(VEHICLE_DB_URL)
                fleet_response.raise_for_status()
                fleet_rows = _extract_fleet_rows(fleet_response.json())
            if fleet_rows:
                _vehicle_db = {
                    str(item.get("vehicleCode", item.get("VehicleCode",
                        item.get("fleetNumber", item.get("FleetNumber"))))): item
                    for item in fleet_rows if isinstance(item, dict)
                    and item.get("vehicleCode", item.get("VehicleCode",
                        item.get("fleetNumber", item.get("FleetNumber")))) is not None
                }
                _vehicle_db_loaded_at = time.time()
        except Exception as error:
            print("[VEHICLE-SESSIONS-ALL] fleet refresh failed: " + str(error)[:140])

    # Restore persisted records before refreshing GPS, so history survives Render restarts.
    await _load_persisted_vehicle_sessions()

    # Always refresh live GPS here; the panel must not depend on visiting the map.
    try:
        live_result = await live()
        if isinstance(live_result, JSONResponse) and live_result.status_code >= 400:
            try:
                error_payload = json.loads(live_result.body.decode("utf-8"))
            except Exception:
                error_payload = {}
            message = error_payload.get("error") or "Źródło GPS ZTM zwróciło błąd HTTP " + str(live_result.status_code)
            return JSONResponse(
                status_code=live_result.status_code,
                content={"sessions": [], "count": 0, "source": "ZTM GPS v2", "error": message},
            )
    except Exception as error:
        message = "Nie udało się odświeżyć danych GPS ZTM: " + str(error)[:180]
        return JSONResponse(status_code=502, content={"sessions": [], "count": 0, "source": "ZTM GPS v2", "error": message})

    rows = []
    for record in _vehicle_sessions.values():
        row = dict(record)
        code = str(row.get("vehicleCode") or "")
        fleet_info = _vehicle_db.get(code, {}) if isinstance(_vehicle_db, dict) else {}
        carrier = str(row.get("carrier") or "").strip()
        if carrier.casefold() in ("—", "-", "brak", "unknown", "null"):
            carrier = ""
        carrier = carrier or _vehicle_carrier_name(fleet_info)
        group = _classify_ztm_operator(carrier, row.get("line"))
        if not group:
            # Unknown operator data must not be falsely assigned to another company.
            continue
        row["carrier"] = carrier
        row["carrierGroup"] = group
        rows.append(row)

    route_ids = sorted({str(row.get("routeId") or "") for row in rows if row.get("routeId")})
    schedules = {}
    # Cache'ujemy wyłącznie godziny pierwszego i ostatniego przystanku
    # każdej brygady. Pełne stopTimes dla wielu tras niepotrzebnie
    # zużywały RAM i przez limit jednego wpisu były stale pobierane od nowa.
    schedule_semaphore = asyncio.Semaphore(8)

    def parse_schedule_minutes(value):
        if value is None:
            return None
        match = re.search(r"(\d{1,2}):(\d{2})(?::\d{2})?", str(value).strip())
        if not match:
            return None
        hour, minute = int(match.group(1)), int(match.group(2))
        return hour * 60 + minute if hour <= 47 and minute <= 59 else None

    def format_schedule_minutes(value):
        return "{:02d}:{:02d}".format((value // 60) % 24, value % 60)

    async def load_route_schedule(route_id, client):
        cache_key = today + ":" + route_id
        cached = _vehicle_duty_schedule_cache.get(cache_key)
        if cached and time.time() - cached.get("loaded_at", 0) <= 1800:
            return route_id, cached.get("services", {})
        async with schedule_semaphore:
            cached = _vehicle_duty_schedule_cache.get(cache_key)
            if cached and time.time() - cached.get("loaded_at", 0) <= 1800:
                return route_id, cached.get("services", {})
            try:
                response = await client.get(
                    "https://ckan2.multimediagdansk.pl/stopTimes",
                    params={"date": today, "routeId": route_id},
                    timeout=httpx.Timeout(12.0, connect=5.0),
                )
                response.raise_for_status()
                raw = response.json()
                records = raw if isinstance(raw, list) else []
                if isinstance(raw, dict):
                    records = (raw.get("stopTimes") or raw.get("stop_times") or
                               raw.get("results") or raw.get("data") or [])
                    if isinstance(records, dict):
                        records = (records.get("stopTimes") or records.get("stop_times") or
                                   records.get("results") or [])
                    if not records:
                        for value in raw.values():
                            if isinstance(value, dict):
                                records = (value.get("stopTimes") or value.get("stop_times") or
                                           value.get("results") or [])
                                if records:
                                    break

                summaries = {}
                for item in records:
                    if not isinstance(item, dict):
                        continue
                    service = str(item.get("busServiceName") or item.get("bus_service_name") or
                                  item.get("vehicleService") or item.get("vehicle_service") or "").strip()
                    if not service:
                        continue
                    try:
                        sequence = int(float(item.get("stopSequence", item.get("stop_sequence", 0)) or 0))
                    except (TypeError, ValueError):
                        sequence = 0
                    departure = parse_schedule_minutes(item.get("departureTime") or item.get("departure_time"))
                    arrival = parse_schedule_minutes(item.get("arrivalTime") or item.get("arrival_time"))
                    summary = summaries.setdefault(service, {
                        "first_sequence": sequence, "last_sequence": sequence,
                        "first_departure": None, "last_arrival": None,
                    })
                    if sequence < summary["first_sequence"]:
                        summary["first_sequence"] = sequence
                        summary["first_departure"] = departure
                    elif sequence == summary["first_sequence"] and departure is not None:
                        old = summary["first_departure"]
                        summary["first_departure"] = departure if old is None else min(old, departure)
                    if sequence > summary["last_sequence"]:
                        summary["last_sequence"] = sequence
                        summary["last_arrival"] = arrival
                    elif sequence == summary["last_sequence"] and arrival is not None:
                        old = summary["last_arrival"]
                        summary["last_arrival"] = arrival if old is None else max(old, arrival)
                    if summary["first_departure"] is None and sequence == summary["first_sequence"]:
                        summary["first_departure"] = departure
                    if summary["last_arrival"] is None and sequence == summary["last_sequence"]:
                        summary["last_arrival"] = arrival

                compact = {
                    service: {
                        "startedAt": format_schedule_minutes(item["first_departure"]) if item["first_departure"] is not None else "—",
                        "endedAt": format_schedule_minutes(item["last_arrival"]) if item["last_arrival"] is not None else "—",
                        "scheduledTimesFromZtm": item["first_departure"] is not None or item["last_arrival"] is not None,
                    }
                    for service, item in summaries.items()
                }
                _vehicle_duty_schedule_cache[cache_key] = {
                    "loaded_at": time.time(), "services": compact
                }
                if len(_vehicle_duty_schedule_cache) > 100:
                    oldest = sorted(
                        _vehicle_duty_schedule_cache,
                        key=lambda key: _vehicle_duty_schedule_cache[key].get("loaded_at", 0)
                    )[:-100]
                    for old_key in oldest:
                        _vehicle_duty_schedule_cache.pop(old_key, None)
                return route_id, compact
            except Exception as error:
                print("[VEHICLE-SESSIONS-ALL] timetable " + route_id + " failed: " + str(error)[:120])
                return route_id, cached.get("services", {}) if cached else {}

    try:
        async with httpx.AsyncClient(timeout=httpx.Timeout(14.0, connect=5.0), follow_redirects=True) as client:
            results = await asyncio.gather(
                *(load_route_schedule(route_id, client) for route_id in route_ids)
            )
            schedules = dict(results)
    except Exception as error:
        print("[VEHICLE-SESSIONS-ALL] timetable lookup failed: " + str(error)[:160])

    for row in rows:
        service = str(row.get("vehicleService") or "").strip()
        route_id = str(row.get("routeId") or "")
        summary = schedules.get(route_id, {}).get(service)
        if summary:
            row["startedAt"] = summary["startedAt"]
            row["endedAt"] = summary["endedAt"]
            row["scheduledTimesFromZtm"] = summary["scheduledTimesFromZtm"]
        else:
            row["startedAt"] = "—"
            row["endedAt"] = "—"
            row["scheduledTimesFromZtm"] = False
        # These are planned timetable times, not the time the GPS first/last saw the vehicle.
        row["lastSeenAt"] = None
    rows.sort(key=lambda row: (
        {"GAiT": 0, "Relobus": 1, "PKS Gdańsk": 2}.get(row.get("carrierGroup"), 9),
        str(row.get("vehicleCode") or "").zfill(8)
    ))
    result = {"date": today, "sessions": rows, "count": len(rows),
              "source": "ZTM stopTimes — planowane godziny wyjazdu i zjazdu"}
    _vehicle_sessions_all_response_cache = result
    _vehicle_sessions_all_response_loaded_at = time.time()
    return result
    
@app.get("/api/fleet")
async def fleet(city: str = "gdansk"):
    if city == "gdynia":
        return await gdynia_fleet_list()
    global _vehicle_db, _vehicle_db_loaded_at
    try:
        if not _vehicle_db or time.time() - _vehicle_db_loaded_at > 3600:
            headers = {"Accept": "application/json", "User-Agent": "Transportie/1.0 (ZTM Gdansk fleet database)"}
            async with httpx.AsyncClient(timeout=httpx.Timeout(25.0, connect=10.0), follow_redirects=True, headers=headers) as client:
                response = await client.get(VEHICLE_DB_URL)
                response.raise_for_status()
                data = response.json()
            rows = _extract_fleet_rows(data)
            if not rows:
                raise ValueError("Baza pojazdów ZTM nie zawiera rozpoznanej listy pojazdów.")
            _vehicle_db = {str(item.get("vehicleCode")): item for item in rows if isinstance(item, dict) and item.get("vehicleCode") is not None}
            _vehicle_db_loaded_at = time.time()
        return {"vehicles": list(_vehicle_db.values()), "count": len(_vehicle_db), "lastUpdate": datetime.fromtimestamp(_vehicle_db_loaded_at, ZoneInfo("Europe/Warsaw")).strftime("%Y-%m-%d %H:%M:%S")}
    except Exception as error:
        return JSONResponse(status_code=502, content={"vehicles": [], "count": 0, "lastUpdate": None, "error": "Nie udało się pobrać bazy pojazdów: " + str(error)[:240]})


def _gtfs_rt_json_records(payload):
    """Normalize JSON-form GTFS-Realtime responses used by some CKAN gateways."""
    entities = payload.get("entity", payload.get("entities", [])) if isinstance(payload, dict) else []
    vehicles, updates = [], {}
    for entity in entities if isinstance(entities, list) else []:
        if not isinstance(entity, dict) or entity.get("is_deleted") or entity.get("isDeleted"):
            continue
        vehicle = entity.get("vehicle") or entity.get("vehicle_position") or entity.get("vehiclePosition")
        if isinstance(vehicle, dict):
            position = vehicle.get("position") or {}
            trip = vehicle.get("trip") or {}
            descriptor = vehicle.get("vehicle") or vehicle.get("vehicle_descriptor") or {}
            vehicles.append({
                "vehicleCode": descriptor.get("label") or descriptor.get("id"),
                "vehicleId": descriptor.get("id") or descriptor.get("label"),
                "routeId": trip.get("route_id") or trip.get("routeId"),
                "tripId": trip.get("trip_id") or trip.get("tripId"),
                "lat": position.get("latitude"), "lon": position.get("longitude"),
                "speed": position.get("speed"), "heading": position.get("bearing"),
                "gpsTimestamp": vehicle.get("timestamp"),
            })
        update = entity.get("trip_update") or entity.get("tripUpdate")
        if isinstance(update, dict):
            trip = update.get("trip") or {}
            trip_id = str(trip.get("trip_id") or trip.get("tripId") or "")
            if trip_id:
                delay = None
                for stop_update in update.get("stop_time_update", update.get("stopTimeUpdate", [])) or []:
                    for event_name in ("departure", "arrival"):
                        event = stop_update.get(event_name) or {}
                        if event.get("delay") is not None:
                            delay = event.get("delay")
                            break
                    if delay is not None:
                        break
                if delay is not None:
                    updates[trip_id] = {"delayInSeconds": int(delay), "routeId": trip.get("route_id") or ""}
    header = payload.get("header") or {}
    return vehicles, updates, header.get("timestamp")


async def _load_gdansk_gtfs_rt_data(client):
    """Read official Gdansk GTFS-RT protobuf feeds and normalize vehicle positions."""
    from google.transit import gtfs_realtime_pb2

    async def download(url):
        response = await client.get(url, timeout=httpx.Timeout(9.0, connect=4.0))
        response.raise_for_status()
        return response.content

    # Read the dedicated feeds concurrently to avoid downloading unrelated
    # entities; use the combined feed only when both dedicated endpoints fail.
    payloads = []
    separate = await asyncio.gather(
        download(GTFS_RT_VEHICLE_POSITIONS_URL),
        download(GTFS_RT_TRIP_UPDATES_URL),
        return_exceptions=True,
    )
    payloads.extend(item for item in separate if isinstance(item, bytes) and item)
    if not payloads:
        payloads.append(await download(GTFS_RT_ALL_URL))

    vehicles, trip_updates, feed_timestamp = [], {}, None
    for content in payloads:
        if not content:
            continue
        if content.lstrip().startswith(b"{"):
            json_vehicles, json_updates, json_timestamp = _gtfs_rt_json_records(json.loads(content.decode("utf-8")))
            vehicles.extend(json_vehicles)
            trip_updates.update(json_updates)
            feed_timestamp = json_timestamp or feed_timestamp
            continue
        message = gtfs_realtime_pb2.FeedMessage()
        message.ParseFromString(content)
        if message.HasField("header") and message.header.HasField("timestamp"):
            feed_timestamp = int(message.header.timestamp) or feed_timestamp
        for entity in message.entity:
            if entity.HasField("vehicle"):
                item = entity.vehicle
                trip = item.trip if item.HasField("trip") else None
                position = item.position if item.HasField("position") else None
                descriptor = item.vehicle if item.HasField("vehicle") else None
                if position is None or descriptor is None:
                    continue
                vehicles.append({
                    "vehicleCode": descriptor.label or descriptor.id,
                    "vehicleId": descriptor.id or descriptor.label,
                    "routeId": (trip.route_id if trip else ""),
                    "tripId": (trip.trip_id if trip else ""),
                    "lat": position.latitude,
                    "lon": position.longitude,
                    "speed": position.speed if position.HasField("speed") else None,
                    "heading": position.bearing if position.HasField("bearing") else None,
                    "gpsTimestamp": int(item.timestamp) if item.HasField("timestamp") else None,
                })
            if entity.HasField("trip_update"):
                update = entity.trip_update
                trip_id = update.trip.trip_id if update.HasField("trip") else ""
                if trip_id:
                    delay = None
                    for stop_update in update.stop_time_update:
                        for event_name in ("departure", "arrival"):
                            if stop_update.HasField(event_name):
                                event = getattr(stop_update, event_name)
                                if event.HasField("delay"):
                                    delay = int(event.delay)
                                    break
                        if delay is not None:
                            break
                    if delay is not None:
                        trip_updates[trip_id] = {
                            "delayInSeconds": delay,
                            "routeId": update.trip.route_id if update.HasField("trip") else "",
                        }
    if not vehicles:
        raise ValueError("Oficjalny GTFS-RT ZTM nie zawiera pozycji pojazdów.")
    route_names = {}
    try:
        route_names = {str(row["routeId"]): str(row["routeShortName"])
                       for row in await _gdansk_gtfs_routes()}
    except Exception as error:
        print("[GTFS-RT GDAŃSK] Nie udało się pobrać nazw linii: " + str(error)[:120])
    normalized = []
    seen = set()
    for item in vehicles:
        code = str(item.get("vehicleCode") or item.get("vehicleId") or "").strip()
        try:
            lat, lon = float(item.get("lat")), float(item.get("lon"))
        except (TypeError, ValueError):
            continue
        if not code or not (53.8 <= lat <= 54.8 and 18.0 <= lon <= 19.2):
            continue
        trip_id = str(item.get("tripId") or "")
        update = trip_updates.get(trip_id, {})
        route_id = str(item.get("routeId") or update.get("routeId") or "")
        speed = item.get("speed")
        try:
            speed = round(float(speed) * 3.6, 1) if speed is not None else None
        except (TypeError, ValueError):
            speed = None
        delay = update.get("delayInSeconds")
        normalized.append({
            **item,
            "vehicleCode": code,
            "vehicleId": str(item.get("vehicleId") or code),
            "routeId": route_id,
            "routeShortName": route_names.get(route_id, route_id or "—"),
            "tripId": trip_id,
            "lat": lat, "lon": lon,
            "speed": speed,
            "delay": delay,
            "delayInSeconds": delay,
            "generated": item.get("gpsTimestamp") or feed_timestamp,
            "sourceCity": "gdansk",
        })
    if not normalized:
        raise ValueError("GTFS-RT ZTM nie zawiera poprawnych pozycji w granicach Gdańska.")
    return {"vehicles": normalized, "lastUpdate": feed_timestamp, "source": "ZTM Gdańsk GTFS-Realtime"}


async def _live_uncached():
    global _vehicle_db, _vehicle_db_loaded_at
    headers = {
        "Accept": "application/x-protobuf, application/octet-stream, application/json",
        "User-Agent": "Transportie/1.0 (ZTM Gdansk GTFS-Realtime)",
    }
    try:
        async with httpx.AsyncClient(timeout=httpx.Timeout(35.0, connect=8.0),
                                     follow_redirects=True, headers=headers) as client:
            # Keep the proven ZTM GPS v2 feed as the primary live source.
            # GTFS-Realtime remains available as a fallback if GPS v2 is unavailable.
            try:
                response = await client.get(GPS_URL)
                response.raise_for_status()
                data = response.json()
                if not isinstance(data, dict):
                    raise ValueError("Źródło GPS zwróciło nieoczekiwany format danych.")
                data["_live_source"] = "ZTM GPS v2"
            except Exception as gps_error:
                print("[ZTM GPS v2] Błąd feedu, używam awaryjnego GTFS-RT: " +
                      str(gps_error)[:180])
                data = await _load_gdansk_gtfs_rt_data(client)

            # Fleet metadata is optional. Never hold up the live GPS response
            # while a second, static dataset is downloading.
            if time.time() - _vehicle_db_loaded_at > 3600:
                asyncio.create_task(_refresh_vehicle_db_background())

        raw_vehicles = (data.get("vehicles") or data.get("Vehicles") or
                       data.get("vehiclePositions") or data.get("VehiclePositions") or [])
        if isinstance(raw_vehicles, dict):
            raw_vehicles = list(raw_vehicles.values())
        if not isinstance(raw_vehicles, list) or not raw_vehicles:
            queue, candidates = [data], []
            while queue:
                node = queue.pop(0)
                if isinstance(node, list):
                    dict_rows = [item for item in node if isinstance(item, dict)]
                    if dict_rows and any(
                        any(key in item for key in ("vehicleCode", "VehicleCode",
                            "vehicleId", "VehicleId", "Lat", "lat", "latitude", "position"))
                        for item in dict_rows):
                        candidates.append(dict_rows)
                    else:
                        queue.extend(item for item in node if isinstance(item, (dict, list)))
                elif isinstance(node, dict):
                    queue.extend(value for value in node.values() if isinstance(value, (dict, list)))
            raw_vehicles = max(candidates, key=len) if candidates else []
        if not isinstance(raw_vehicles, list) or not raw_vehicles:
            raise ValueError("Źródło GPS nie zawiera obecnie żadnych pozycji pojazdów.")

        vehicles = []
        for raw in raw_vehicles:
            if not isinstance(raw, dict):
                continue
            vehicle = dict(raw)
            position = vehicle.get("position") or vehicle.get("Position") or vehicle.get("location") or vehicle.get("Location") or {}
            if isinstance(position, dict):
                for key in ("lat", "latitude", "Latitude", "Lat"):
                    if vehicle.get("lat") is None and position.get(key) is not None:
                        vehicle["lat"] = position[key]
                        break
                for key in ("lon", "lng", "longitude", "Longitude", "Lon"):
                    if vehicle.get("lon") is None and position.get(key) is not None:
                        vehicle["lon"] = position[key]
                        break
            aliases = {
                "vehicleCode": ("VehicleCode", "vehiclecode", "fleetNumber", "FleetNumber"),
                "routeShortName": ("Line", "line", "routeShortName"),
                "routeId": ("RouteId", "routeID", "route_id", "routeid"),
                "tripId": ("TripId", "trip_id", "tripID", "Route", "route"),
                "vehicleService": ("VehicleService", "vehicle_service", "BusServiceName", "busServiceName", "bus_service_name"),
                "scheduledTripStartTime": ("ScheduledTripStartTime", "scheduled_trip_start_time", "TripStartTime"),
                "vehicleId": ("VehicleId", "vehicle_id"),
                "speed": ("Speed",),
                "delay": ("Delay",),
                "lat": ("Lat", "latitude", "Latitude"),
                "lon": ("Lon", "lng", "longitude", "Longitude"),
                "gpsQuality": ("GPSQuality", "gps_quality"),
                "generated": ("DataGenerated", "dataGenerated", "generated"),
                "headsign": ("Headsign",),
                "direction": ("Direction",),
                "heading": ("Heading", "heading", "Bearing", "bearing", "Azimuth", "azimuth", "DirectionAngle", "directionAngle", "Course", "course"),
            }
            for target, sources in aliases.items():
                if vehicle.get(target) is None:
                    for source in sources:
                        if vehicle.get(source) is not None:
                            vehicle[target] = vehicle[source]
                            break
            try:
                vehicle["lat"] = float(vehicle.get("lat"))
                vehicle["lon"] = float(vehicle.get("lon"))
            except (TypeError, ValueError):
                continue
            if not (53.8 <= vehicle["lat"] <= 54.8 and 18.0 <= vehicle["lon"] <= 19.2):
                continue
            if vehicle.get("vehicleCode") is None and vehicle.get("vehicleId") is not None:
                vehicle["vehicleCode"] = vehicle["vehicleId"]
            if vehicle.get("vehicleCode") is None:
                continue
            code = vehicle.get("vehicleCode")
            fleet = _vehicle_db.get(str(code), {}) if code is not None else {}
            vehicle["carrier"] = _vehicle_carrier_name(fleet) or ""
            vehicle["fleetInfo"] = fleet
            vehicles.append(vehicle)

        _record_vehicle_sessions(vehicles)
        asyncio.create_task(_persist_vehicle_sessions())
        return {
            "lastUpdate": data.get("lastUpdate"),
            "vehicles": vehicles,
            "count": len(vehicles),
            "source": data.get("_live_source") or data.get("source") or "ZTM Gdańsk GTFS-Realtime",
        }
    except Exception as error:
        return JSONResponse(status_code=502, content={
            "lastUpdate": None, "vehicles": [], "count": 0,
            "source": "ZTM Gdańsk GTFS-Realtime",
            "error": "Nie udało się pobrać danych GPS ZTM: " + str(error)[:240],
        })


@app.get("/api/live")
async def live(city: str = "gdansk"):
    if city == "gdynia":
        return await _gdynia_live()
    """Serve one shared GPS refresh to all callers and reuse it briefly.

    This prevents the map and history panels from triggering duplicate ZTM
    downloads and Supabase writes when they refresh at nearly the same time.
    A short stale fallback keeps the map usable during brief upstream outages.
    """
    global _live_response_cache, _live_response_loaded_at
    async with _live_response_lock:
        now = time.time()
        if _live_response_cache is not None and now - _live_response_loaded_at < 12:
            return {**_live_response_cache, "cached": True}

        result = await _live_uncached()
        if isinstance(result, JSONResponse):
            if (_live_response_cache is not None
                    and time.time() - _live_response_loaded_at < 45):
                return {**_live_response_cache, "cached": True, "stale": True}
            return result

        _live_response_cache = result
        _live_response_loaded_at = time.time()
        return result

@app.get("/api/auth/config")
async def auth_config():
    # Safe diagnostics only: never return secret values.
    configured = bool(SUPABASE_URL and SUPABASE_KEY)
    result = {
        "enabled": configured,
        "has_service_role": bool(SUPABASE_SERVICE_ROLE_KEY),
        "owner_configured": bool(OWNER_USERNAME),
        "supabase_key_parts": len(_supabase_parts),
        "auth_service_reachable": False,
    }
    if not configured:
        result["message"] = "Logowanie nie jest skonfigurowane w Render."
        return result
    try:
        async with httpx.AsyncClient(timeout=8) as client:
            response = await client.get(
                SUPABASE_URL + "/auth/v1/settings",
                headers={"apikey": SUPABASE_KEY},
            )
        result["auth_service_reachable"] = response.status_code == 200
        if response.status_code != 200:
            result["message"] = "Supabase odpowiada, ale odrzuca klucz API lub konfigurację projektu (HTTP " + str(response.status_code) + ")."
    except httpx.RequestError as error:
        # Keep diagnostics useful without exposing project URLs or API keys.
        result["message"] = "Render nie może połączyć się z Supabase (" + type(error).__name__ + ")."
    return result


@app.post("/api/auth/signup")
async def auth_signup(payload: dict):
    if not SUPABASE_URL or not SUPABASE_KEY:
        return JSONResponse(status_code=503, content={"message": "Logowanie nie jest skonfigurowane w Render."})
    if not SUPABASE_SERVICE_ROLE_KEY:
        return JSONResponse(status_code=503, content={"message": "Brakuje klucza administracyjnego. W istniejącej zmiennej SUPABASE_KEY ustaw wartość w formacie: klucz_publishable|klucz_secret|mallytransportie. Nie dodawaj nowej zmiennej. Klucz secret pozostaje wyłącznie po stronie serwera."})
    username = str(payload.get("username", "")).strip().lower()
    password = str(payload.get("password", ""))
    if not __import__("re").fullmatch(r"[a-z0-9._]{3,24}", username) or len(password) < 8:
        return JSONResponse(status_code=400, content={"message": "Nazwa użytkownika musi mieć 3–24 znaki (a–z, cyfry, kropka lub podkreślenie), a hasło minimum 8 znaków."})
    internal_email = username + "@users.transportie.invalid"
    admin_headers = {
        "apikey": SUPABASE_SERVICE_ROLE_KEY,
        "Authorization": "Bearer " + SUPABASE_SERVICE_ROLE_KEY,
        "Content-Type": "application/json",
    }
    async with httpx.AsyncClient(timeout=20) as client:
        try:
            created = await client.post(
                SUPABASE_URL + "/auth/v1/admin/users",
                headers=admin_headers,
                json={
                    "email": internal_email,
                    "password": password,
                    "email_confirm": True,
                    "user_metadata": {"username": username},
                    "app_metadata": {"transportie_role": "user"},
                },
            )
        except httpx.HTTPError:
            return JSONResponse(status_code=502, content={"message": "Nie udało się połączyć z usługą kont. Spróbuj ponownie."})
        if created.status_code in (409, 422):
            return JSONResponse(status_code=409, content={"message": "Ta nazwa użytkownika jest już zajęta. Wybierz inną."})
        if created.status_code not in (200, 201):
            return JSONResponse(status_code=502, content={"message": "Supabase odrzucił utworzenie konta. Sprawdź klucz administracyjny i konfigurację projektu."})
        try:
            signed_in = await client.post(
                SUPABASE_URL + "/auth/v1/token?grant_type=password",
                headers={"apikey": SUPABASE_KEY, "Content-Type": "application/json"},
                json={"email": internal_email, "password": password},
            )
            data = signed_in.json()
        except (httpx.HTTPError, ValueError):
            return JSONResponse(status_code=502, content={"message": "Konto utworzono, ale automatyczne logowanie się nie powiodło. Zaloguj się ręcznie."})
    if signed_in.status_code != 200:
        return JSONResponse(status_code=502, content={"message": "Konto utworzono, ale automatyczne logowanie się nie powiodło. Zaloguj się ręcznie."})
    return JSONResponse(status_code=200, content=data)


@app.post("/api/auth/login")
async def auth_login(payload: dict):
    if not SUPABASE_URL or not SUPABASE_KEY:
        return JSONResponse(status_code=503, content={"message": "Logowanie nie jest skonfigurowane w Render."})
    username = str(payload.get("username", "")).strip().lower()
    password = str(payload.get("password", ""))
    if not __import__("re").fullmatch(r"[a-zA-Z0-9._]{3,24}", username) or not password:
        return JSONResponse(status_code=400, content={"message": "Podaj poprawną nazwę użytkownika i hasło."})
    internal_email = username + "@users.transportie.invalid"
    try:
        async with httpx.AsyncClient(timeout=15) as client:
            response = await client.post(
                SUPABASE_URL + "/auth/v1/token?grant_type=password",
                headers={"apikey": SUPABASE_KEY, "Content-Type": "application/json"},
                json={"email": internal_email, "password": password},
            )
    except httpx.TimeoutException as error:
        print("[AUTH] Supabase login timeout: " + type(error).__name__)
        return JSONResponse(
            status_code=504,
            content={"message": "Supabase nie odpowiedział na czas. Spróbuj ponownie za chwilę."},
        )
    except httpx.RequestError as error:
        print("[AUTH] Supabase login connection error: " + type(error).__name__)
        return JSONResponse(
            status_code=502,
            content={"message": "Render nie może nawiązać połączenia z Supabase (" + type(error).__name__ + ")."},
        )
    try:
        data = response.json()
    except Exception:
        data = {"message": "Usługa kont zwróciła nieczytelną odpowiedź (HTTP " + str(response.status_code) + ")."}
    return JSONResponse(status_code=response.status_code, content=data)


@app.post("/api/auth/logout")
async def auth_logout(authorization: str = Header(default="")):
    token = authorization.replace("Bearer ", "", 1) if authorization.startswith("Bearer ") else ""
    if not SUPABASE_URL or not SUPABASE_KEY:
        return {"ok": True}
    if token:
        async with httpx.AsyncClient(timeout=15) as client:
            await client.post(
                SUPABASE_URL + "/auth/v1/logout",
                headers={"apikey": SUPABASE_KEY, "Authorization": "Bearer " + token},
            )
    return {"ok": True}


async def get_authenticated_user(authorization: str):
    token = authorization.replace("Bearer ", "", 1) if authorization.startswith("Bearer ") else ""
    if not token or not SUPABASE_URL or not SUPABASE_KEY:
        raise ValueError("Zaloguj się ponownie.")
    async with httpx.AsyncClient(timeout=15) as client:
        response = await client.get(
            SUPABASE_URL + "/auth/v1/user",
            headers={"apikey": SUPABASE_KEY, "Authorization": "Bearer " + token},
        )
    if response.status_code != 200:
        raise ValueError("Sesja wygasła. Zaloguj się ponownie.")
    return response.json()


@app.get("/api/account/favorites")
async def account_get_favorites(authorization: str = Header(default="")):
    try:
        user = await get_authenticated_user(authorization)
    except ValueError as error:
        return JSONResponse(status_code=401, content={"message": str(error)})
    metadata = user.get("user_metadata") or {}
    favorites = metadata.get("transportie_favorites", [])
    if not isinstance(favorites, list):
        favorites = []
    return {"favorites": [str(item) for item in favorites if str(item).strip()]}


@app.post("/api/account/favorites")
async def account_save_favorites(payload: dict, authorization: str = Header(default="")):
    try:
        user = await get_authenticated_user(authorization)
    except ValueError as error:
        return JSONResponse(status_code=401, content={"message": str(error)})
    favorites = payload.get("favorites", [])
    if not isinstance(favorites, list) or len(favorites) > 500:
        return JSONResponse(status_code=400, content={"message": "Nieprawidłowa lista ulubionych."})
    normalized = list(dict.fromkeys(str(item).strip() for item in favorites if str(item).strip()))[:500]
    token = authorization.replace("Bearer ", "", 1) if authorization.startswith("Bearer ") else ""
    try:
        async with httpx.AsyncClient(timeout=15) as client:
            response = await client.put(
                SUPABASE_URL + "/auth/v1/user",
                headers={"apikey": SUPABASE_KEY, "Authorization": "Bearer " + token, "Content-Type": "application/json"},
                json={"data": {"transportie_favorites": normalized}},
            )
    except httpx.RequestError:
        return JSONResponse(status_code=502, content={"message": "Nie udało się połączyć z bazą kont podczas zapisywania ulubionych."})
    if response.status_code != 200:
        return JSONResponse(status_code=502, content={"message": "Supabase nie zapisał ulubionych. Spróbuj ponownie."})
    return {"ok": True, "favorites": normalized}


# Gdynia fleet records are stored in the owner's protected Supabase app_metadata.
_gdynia_fleet_lock = asyncio.Lock()

async def _gdynia_fleet_owner_record(client):
    headers = {"apikey": SUPABASE_SERVICE_ROLE_KEY,
               "Authorization": "Bearer " + SUPABASE_SERVICE_ROLE_KEY}
    for page in range(1, 21):
        response = await client.get(
            SUPABASE_URL + "/auth/v1/admin/users",
            params={"page": page, "per_page": 100}, headers=headers)
        response.raise_for_status()
        users = response.json().get("users", [])
        for item in users:
            username = str((item.get("user_metadata") or {}).get("username", "")).strip().lower()
            if username == OWNER_USERNAME:
                return item, headers
        if len(users) < 100:
            break
    raise RuntimeError("Nie znaleziono konta właściciela w Supabase.")

async def _read_gdynia_fleet():
    if not SUPABASE_SERVICE_ROLE_KEY or not OWNER_USERNAME:
        raise RuntimeError("Brak konfiguracji trwałej bazy Gdyni w Render.")
    async with httpx.AsyncClient(timeout=20) as client:
        owner, _ = await _gdynia_fleet_owner_record(client)
    metadata = owner.get("app_metadata") or {}
    rows = metadata.get("transportie_gdynia_fleet", [])
    return rows if isinstance(rows, list) else []

async def require_gdynia_fleet_editor(authorization: str):
    if not SUPABASE_SERVICE_ROLE_KEY:
        raise RuntimeError("Brakuje SUPABASE_SERVICE_ROLE_KEY w Render.")
    user = await get_authenticated_user(authorization)
    metadata = user.get("user_metadata") or {}
    username = str(metadata.get("username", "")).strip().lower()
    role = str((user.get("app_metadata") or {}).get("transportie_role", "user")).strip().lower()
    if username != OWNER_USERNAME and role not in ("admin", "moderator"):
        raise PermissionError("Dodawanie pojazdów jest dostępne tylko dla moderatorów i administratorów.")
    return user

@app.get("/api/fleet/gdynia/access")
async def gdynia_fleet_access(authorization: str = Header(default="")):
    try:
        user = await get_authenticated_user(authorization)
        username = str((user.get("user_metadata") or {}).get("username", "")).strip().lower()
        role = str((user.get("app_metadata") or {}).get("transportie_role", "user")).strip().lower()
        return {"can_edit": username == OWNER_USERNAME or role in ("admin", "moderator"),
                "role": "owner" if username == OWNER_USERNAME else role}
    except Exception:
        return {"can_edit": False, "role": "guest"}

@app.get("/api/fleet/gdynia")
async def gdynia_fleet_list():
    try:
        rows = await _read_gdynia_fleet()
        rows.sort(key=lambda item: str(item.get("vehicleCode", "")).zfill(8))
        return {"vehicles": rows, "count": len(rows), "source": "Baza Transportie · ZKM Gdynia"}
    except Exception as error:
        return JSONResponse(status_code=503, content={"vehicles": [], "count": 0,
            "error": "Nie udało się odczytać bazy ZKM Gdynia: " + str(error)[:180]})

@app.post("/api/fleet/gdynia")
async def gdynia_fleet_add(payload: dict, authorization: str = Header(default="")):
    try:
        await require_gdynia_fleet_editor(authorization)
    except PermissionError as error:
        return JSONResponse(status_code=403, content={"message": str(error)})
    except Exception as error:
        return JSONResponse(status_code=401, content={"message": str(error)})
    code = str(payload.get("vehicleCode", "")).strip()
    if not code or len(code) > 24 or not code.replace("-", "").replace("_", "").isalnum():
        return JSONResponse(status_code=400, content={"message": "Podaj prawidłowy numer taborowy."})
    row = {"vehicleCode": code}
    for key, limit in (("brand", 60), ("model", 100), ("carrier", 100),
                       ("vehicleType", 40), ("productionYear", 4), ("notes", 300)):
        value = str(payload.get(key, "") or "").strip()
        if len(value) > limit:
            return JSONResponse(status_code=400, content={"message": "Za długa wartość pola: " + key})
        if value:
            row[key] = value
    async with _gdynia_fleet_lock:
        try:
            rows = await _read_gdynia_fleet()
            if any(str(item.get("vehicleCode", "")).casefold() == code.casefold() for item in rows):
                return JSONResponse(status_code=409, content={"message": "Pojazd o takim numerze już istnieje w bazie."})
            rows.append(row)
            if len(rows) > 3000:
                return JSONResponse(status_code=400, content={"message": "Osiągnięto limit 3000 pojazdów."})
            async with httpx.AsyncClient(timeout=25) as client:
                owner, headers = await _gdynia_fleet_owner_record(client)
                app_metadata = dict(owner.get("app_metadata") or {})
                app_metadata["transportie_gdynia_fleet"] = rows
                response = await client.put(
                    SUPABASE_URL + "/auth/v1/admin/users/" + str(owner.get("id")),
                    headers={**headers, "Content-Type": "application/json"},
                    json={"app_metadata": app_metadata})
                response.raise_for_status()
            return {"ok": True, "vehicle": row, "count": len(rows)}
        except Exception as error:
            return JSONResponse(status_code=502, content={"message": "Nie udało się zapisać pojazdu w Supabase: " + str(error)[:180]})

async def require_owner(authorization: str):
    if not SUPABASE_SERVICE_ROLE_KEY:
        raise RuntimeError("Brakuje SUPABASE_SERVICE_ROLE_KEY w zmiennych Render.")
    owner_name = OWNER_USERNAME.strip().lower()
    if not owner_name:
        raise RuntimeError("Ustaw OWNER_USERNAME w zmiennych Render na swoją nazwę użytkownika.")
    user = await get_authenticated_user(authorization)
    username = str((user.get("user_metadata") or {}).get("username", "")).strip().lower()
    if username != owner_name:
        raise PermissionError("Brak uprawnień właściciela.")
    return user


@app.get("/api/admin/me")
async def admin_me(authorization: str = Header(default="")):
    try:
        user = await require_owner(authorization)
        return {"is_owner": True, "username": (user.get("user_metadata") or {}).get("username", "")}
    except Exception:
        return {"is_owner": False}


@app.get("/api/admin/users")
async def admin_users(authorization: str = Header(default="")):
    try:
        await require_owner(authorization)
    except PermissionError as error:
        return JSONResponse(status_code=403, content={"message": str(error)})
    except Exception as error:
        return JSONResponse(status_code=503, content={"message": str(error)})
    headers = {"apikey": SUPABASE_SERVICE_ROLE_KEY, "Authorization": "Bearer " + SUPABASE_SERVICE_ROLE_KEY}
    try:
        async with httpx.AsyncClient(timeout=20) as client:
            response = await client.get(SUPABASE_URL + "/auth/v1/admin/users", params={"page": 1, "per_page": 100}, headers=headers)
            response.raise_for_status()
            payload = response.json()
        users = payload.get("users", []) if isinstance(payload, dict) else []
        result = []
        for item in users:
            metadata = item.get("user_metadata") or {}
            app_metadata = item.get("app_metadata") or {}
            result.append({
                "id": item.get("id"),
                "username": metadata.get("username") or str(item.get("email", "")).split("@")[0],
                "role": app_metadata.get("transportie_role", "user"),
                "created_at": item.get("created_at", ""),
            })
        result.sort(key=lambda item: item["username"].lower())
        return {"users": result}
    except Exception:
        return JSONResponse(status_code=502, content={"message": "Nie udało się pobrać listy kont z Supabase."})


@app.delete("/api/admin/users/{user_id}")
async def admin_delete_user(user_id: str, authorization: str = Header(default="")):
    try:
        owner = await require_owner(authorization)
    except PermissionError as error:
        return JSONResponse(status_code=403, content={"message": str(error)})
    except Exception as error:
        return JSONResponse(status_code=503, content={"message": str(error)})

    # Właściciel nie może usunąć własnego konta z poziomu panelu.
    if str(owner.get("id", "")) == str(user_id):
        return JSONResponse(status_code=400, content={"message": "Nie można usunąć konta właściciela."})

    headers = {
        "apikey": SUPABASE_SERVICE_ROLE_KEY,
        "Authorization": "Bearer " + SUPABASE_SERVICE_ROLE_KEY,
    }
    try:
        async with httpx.AsyncClient(timeout=20) as client:
            response = await client.delete(
                SUPABASE_URL + "/auth/v1/admin/users/" + user_id,
                headers=headers,
            )
            response.raise_for_status()
        return {"ok": True}
    except Exception:
        return JSONResponse(status_code=502, content={"message": "Nie udało się usunąć konta z Supabase."})


@app.post("/api/admin/users/{user_id}/role")
async def admin_set_role(user_id: str, payload: dict, authorization: str = Header(default="")):
    try:
        await require_owner(authorization)
    except PermissionError as error:
        return JSONResponse(status_code=403, content={"message": str(error)})
    except Exception as error:
        return JSONResponse(status_code=503, content={"message": str(error)})
    role = str(payload.get("role", ""))
    if role not in ("user", "vip", "moderator", "admin"):
        return JSONResponse(status_code=400, content={"message": "Nieprawidłowa ranga."})
    headers = {"apikey": SUPABASE_SERVICE_ROLE_KEY, "Authorization": "Bearer " + SUPABASE_SERVICE_ROLE_KEY, "Content-Type": "application/json"}
    try:
        async with httpx.AsyncClient(timeout=20) as client:
            target_response = await client.get(
                SUPABASE_URL + "/auth/v1/admin/users/" + user_id,
                headers=headers,
            )
            target_response.raise_for_status()
            target_user = target_response.json()
            app_metadata = dict(target_user.get("app_metadata") or {})
            app_metadata["transportie_role"] = role
            response = await client.put(
                SUPABASE_URL + "/auth/v1/admin/users/" + user_id,
                headers=headers,
                json={"app_metadata": app_metadata},
            )
            response.raise_for_status()
        return {"ok": True, "role": role}
    except Exception:
        return JSONResponse(status_code=502, content={"message": "Nie udało się zmienić rangi. Sprawdź identyfikator konta i konfigurację Supabase."})



# Gdynia uses its own official GTFS and GTFS-Realtime feeds. Keep its caches
# separate from Gdansk so stop/route IDs can never be mixed between cities.
GDYNIA_GTFS_URL = "https://api.zdiz.gdynia.pl/pt/gtfs.zip"
GDYNIA_VEHICLE_POSITIONS_URL = "https://api.zdiz.gdynia.pl/pt/gdynia-gtfs-rt-vehiclePositions"
GDYNIA_VEHICLE_POSITIONS_LEGACY_URL = "https://api.zdiz.gdynia.pl/pt/gdynia-vehiclePositions"
_gdynia_gtfs_bytes = None
_gdynia_gtfs_loaded_at = 0
_gdynia_gtfs_lock = asyncio.Lock()
_gdynia_gtfs_metadata = None
_gdynia_live_cache = None
_gdynia_live_loaded_at = 0
_gdynia_schedule_lock = asyncio.Lock()

async def _gdynia_feed():
    global _gdynia_gtfs_bytes, _gdynia_gtfs_loaded_at, _gdynia_gtfs_metadata
    refresh_due = (not _gdynia_gtfs_bytes or time.time() - _gdynia_gtfs_loaded_at > 21600)
    if refresh_due:
        async with _gdynia_gtfs_lock:
            refresh_due = (not _gdynia_gtfs_bytes or time.time() - _gdynia_gtfs_loaded_at > 21600)
            if refresh_due:
                try:
                    async with httpx.AsyncClient(
                        timeout=httpx.Timeout(90.0, connect=15.0),
                        follow_redirects=True,
                        headers={"Accept": "application/zip,application/octet-stream,*/*",
                                 "User-Agent": "Transportie/1.0"}
                    ) as client:
                        response = await client.get(GDYNIA_GTFS_URL)
                        response.raise_for_status()
                        if not response.content.startswith(b"PK"):
                            raise ValueError("ZDiZ Gdynia nie zwrócił prawidłowego pliku GTFS ZIP.")
                        # Validate the archive before replacing a known-good cached feed.
                        with zipfile.ZipFile(io.BytesIO(response.content)) as archive:
                            bad_member = archive.testzip()
                            if bad_member:
                                raise ValueError("Uszkodzony plik GTFS ZDiZ: " + str(bad_member)[:100])
                            required = {"routes.txt", "stops.txt", "trips.txt", "stop_times.txt"}
                            available = {name.rsplit("/", 1)[-1] for name in archive.namelist()}
                            missing = required - available
                            if missing:
                                raise ValueError("Brak tabel GTFS ZDiZ: " + ", ".join(sorted(missing)))
                        _gdynia_gtfs_bytes = response.content
                        _gdynia_gtfs_loaded_at = time.time()
                        _gdynia_gtfs_metadata = None
                except Exception as download_error:
                    # Keep serving the last valid timetable if the provider is
                    # temporarily unavailable during a scheduled cache refresh.
                    if not _gdynia_gtfs_bytes:
                        raise
                    print("[GDYNIA GTFS] Refresh failed; using last valid feed: " +
                          str(download_error)[:200])
    if _gdynia_gtfs_metadata is None:
        with zipfile.ZipFile(io.BytesIO(_gdynia_gtfs_bytes)) as zf:
            def read_table(filename):
                actual = next((name for name in zf.namelist()
                               if name == filename or name.endswith("/" + filename)), None)
                if not actual:
                    return []
                with zf.open(actual) as raw:
                    return list(csv.DictReader(io.TextIOWrapper(raw, encoding="utf-8-sig", newline="")))
            route_rows = read_table("routes.txt")
            stop_rows = read_table("stops.txt")
            trip_rows = read_table("trips.txt")
            _gdynia_gtfs_metadata = {
                "routes": route_rows,
                "stops": stop_rows,
                "trips": {str(row.get("trip_id", "")): row for row in trip_rows},
                "loaded_at": _gdynia_gtfs_loaded_at,
            }
    return _gdynia_gtfs_metadata

def _gdynia_iter_table(filename):
    if not _gdynia_gtfs_bytes:
        return
    with zipfile.ZipFile(io.BytesIO(_gdynia_gtfs_bytes)) as zf:
        actual = next((name for name in zf.namelist()
                       if name == filename or name.endswith("/" + filename)), None)
        if not actual:
            return
        with zf.open(actual) as raw:
            yield from csv.DictReader(io.TextIOWrapper(raw, encoding="utf-8-sig", newline=""))

def _gdynia_active_services(today_dt):
    today = today_dt.strftime("%Y%m%d")
    weekday = ("monday", "tuesday", "wednesday", "thursday",
               "friday", "saturday", "sunday")[today_dt.weekday()]
    active = set()
    has_calendar = False
    for row in _gdynia_iter_table("calendar.txt"):
        has_calendar = True
        if row.get("start_date", "") <= today <= row.get("end_date", "") and row.get(weekday) == "1":
            active.add(str(row.get("service_id", "")))
    for row in _gdynia_iter_table("calendar_dates.txt"):
        has_calendar = True
        if row.get("date") == today:
            sid = str(row.get("service_id", ""))
            if row.get("exception_type") == "1":
                active.add(sid)
            elif row.get("exception_type") == "2":
                active.discard(sid)
    return active, has_calendar

def _gdynia_clock(value):
    value = str(value or "").strip()
    return value[:5] if len(value) >= 5 else value

async def _gdynia_stop_schedule(stop_id):
    feed = await _gdynia_feed()
    now = datetime.now(ZoneInfo("Europe/Warsaw"))
    active, has_calendar = _gdynia_active_services(now)
    route_names = {str(r.get("route_id")): str(r.get("route_short_name") or r.get("route_long_name") or r.get("route_id"))
                   for r in feed["routes"]}
    grouped = {}
    for row in _gdynia_iter_table("stop_times.txt"):
        if str(row.get("stop_id", "")) != str(stop_id):
            continue
        trip = feed["trips"].get(str(row.get("trip_id", "")))
        if not trip or (has_calendar and str(trip.get("service_id", "")) not in active):
            continue
        rid = str(trip.get("route_id", ""))
        clock = _gdynia_clock(row.get("departure_time") or row.get("arrival_time"))
        if not rid or not clock:
            continue
        grouped.setdefault(rid, []).append({
            "time": clock, "direction": str(trip.get("trip_headsign") or "Kierunek nieznany"),
            "service": "", "tripId": str(row.get("trip_id", "")),
        })
    lines = [{"routeId": rid, "routeShortName": route_names.get(rid, rid),
              "departures": sorted(rows, key=lambda x: x["time"])}
             for rid, rows in grouped.items()]
    lines.sort(key=lambda x: (not x["routeShortName"].isdigit(), x["routeShortName"]))
    stop = next((x for x in feed["stops"] if str(x.get("stop_id", "")) == str(stop_id)), {})
    return {"date": now.strftime("%Y-%m-%d"), "stopId": str(stop_id),
            "stopName": stop.get("stop_name", ""), "lines": lines, "count": len(lines),
            "source": "ZDiZ Gdynia GTFS", "partial": False, "unavailableRoutes": []}

async def _gdynia_line_schedule(route_id, date=""):
    feed = await _gdynia_feed()
    try:
        now = datetime.strptime(date, "%Y-%m-%d").replace(tzinfo=ZoneInfo("Europe/Warsaw")) if date else datetime.now(ZoneInfo("Europe/Warsaw"))
    except ValueError:
        raise ValueError("Nieprawidłowa data rozkładu.")
    active, has_calendar = _gdynia_active_services(now)
    stops = {str(x.get("stop_id", "")): str(x.get("stop_name") or "Przystanek") for x in feed["stops"]}
    trip_rows = {tid: row for tid, row in feed["trips"].items()
                 if str(row.get("route_id", "")) == str(route_id)
                 and (not has_calendar or str(row.get("service_id", "")) in active)}
    grouped = {}
    for row in _gdynia_iter_table("stop_times.txt"):
        tid = str(row.get("trip_id", ""))
        if tid not in trip_rows:
            continue
        sid = str(row.get("stop_id", ""))
        grouped.setdefault(tid, []).append({
            "stopId": sid, "name": stops.get(sid, "Przystanek"),
            "time": _gdynia_clock(row.get("departure_time") or row.get("arrival_time")),
            "sequence": int(row.get("stop_sequence") or 0), "note": "", "onDemand": False,
        })
    courses = []
    for tid, rows in grouped.items():
        rows.sort(key=lambda x: x["sequence"])
        if not rows:
            continue
        trip = trip_rows[tid]
        block_id = str(trip.get("block_id") or "").strip()
        courses.append({"tripId": tid, "service": ("GDYNIA-" + block_id) if block_id else "",
                        "blockId": block_id, "order": "",
                        "routeId": str(trip.get("route_id") or route_id),
                        "direction": str(trip.get("trip_headsign") or rows[-1]["name"]),
                        "start": next((x["time"] for x in rows if x["time"]), ""),
                        "stops": rows})
    courses.sort(key=lambda x: (x["start"] or "99:99", x["direction"]))
    return {"date": now.strftime("%Y-%m-%d"), "courses": courses, "count": len(courses),
            "source": "ZDiZ Gdynia GTFS"}

async def _gdynia_block_schedule(block_id, date=""):
    """Build the public GTFS vehicle block: consecutive trips assigned to one vehicle.
    GTFS block_id is a vehicle-work block, not guaranteed to equal the operator's
    internal brigade number, so the API labels it as a GTFS block.
    """
    feed = await _gdynia_feed()
    try:
        now = datetime.strptime(date, "%Y-%m-%d").replace(tzinfo=ZoneInfo("Europe/Warsaw")) if date else datetime.now(ZoneInfo("Europe/Warsaw"))
    except ValueError:
        raise ValueError("Nieprawidłowa data rozkładu.")
    active, has_calendar = _gdynia_active_services(now)
    wanted = str(block_id or "").strip()
    if wanted.startswith("GDYNIA-"):
        wanted = wanted[len("GDYNIA-"):]
    if not wanted:
        return {"date": now.strftime("%Y-%m-%d"), "blockId": "", "courses": [], "count": 0,
                "source": "ZDiZ Gdynia GTFS", "note": "Brak block_id w danych GTFS."}
    trips = {tid: row for tid, row in feed["trips"].items()
             if str(row.get("block_id") or "").strip() == wanted
             and (not has_calendar or str(row.get("service_id", "")) in active)}
    stop_names = {str(x.get("stop_id", "")): str(x.get("stop_name") or "Przystanek") for x in feed["stops"]}
    route_names = {str(x.get("route_id", "")): str(x.get("route_short_name") or x.get("route_long_name") or x.get("route_id") or "") for x in feed["routes"]}
    grouped = {}
    for row in _gdynia_iter_table("stop_times.txt"):
        tid = str(row.get("trip_id", ""))
        if tid not in trips:
            continue
        sid = str(row.get("stop_id", ""))
        clock = _gdynia_clock(row.get("departure_time") or row.get("arrival_time"))
        grouped.setdefault(tid, []).append({
            "stopId": sid, "name": stop_names.get(sid, "Przystanek"), "time": clock,
            "sequence": int(row.get("stop_sequence") or 0), "note": "", "onDemand": False,
        })
    courses = []
    for tid, rows in grouped.items():
        rows.sort(key=lambda x: x["sequence"])
        if not rows:
            continue
        trip = trips[tid]
        route_id = str(trip.get("route_id") or "")
        times = [x["time"] for x in rows if x["time"]]
        courses.append({
            "tripId": tid, "routeId": route_id, "routeShortName": route_names.get(route_id, route_id),
            "service": "GDYNIA-" + wanted, "order": "",
            "startTime": times[0] if times else "", "endTime": times[-1] if times else "",
            "direction": str(trip.get("trip_headsign") or rows[-1]["name"]),
            "stops": rows,
        })
    courses.sort(key=lambda x: (x["startTime"] or "99:99", str(x["routeShortName"]), x["direction"]))
    return {"date": now.strftime("%Y-%m-%d"), "blockId": wanted, "courses": courses,
            "count": len(courses), "source": "ZDiZ Gdynia GTFS · block_id",
            "note": "Blok GTFS grupuje kursy przypisane do tego samego pojazdu; nie jest potwierdzonym numerem brygady operatora."}




# CristalBUS publishes the current vehicle-to-brigade assignment and the
# detailed timetable for a brigade. Treat it as an enrichment source; official
# ZDiZ GTFS remains the fallback for routes and stop data.
CRISTALBUS_HISTORY_URL = "https://www.cristalbus.pl/History.php"
CRISTALBUS_TIMETABLE_URL = "https://www.cristalbus.pl/Timetable.php"
_cristalbus_history_cache = {}
_cristalbus_history_loaded_at = 0
_cristalbus_history_task = None
_cristalbus_duty_cache = {}


class _CristalBusTableParser(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.rows = []
        self.row = None
        self.cell = None
        self.in_cell = False
        self.cell_links = []
        self.links = []
        self.text_parts = []

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if tag == "tr":
            self.row = []
        elif tag in ("td", "th") and self.row is not None:
            self.cell = []
            self.cell_links = []
            self.in_cell = True
        elif tag == "a":
            href = attrs.get("href") or ""
            if href:
                self.links.append(href)
                if self.in_cell:
                    self.cell_links.append(href)

    def handle_data(self, data):
        if not data:
            return
        self.text_parts.append(data)
        # Some CristalBUS timetable layouts place the course heading outside
        # the table row; preserve it in document order for the same parser.
        if not self.in_cell and re.search(r"Kurs\s+nr\s*\d+", data, re.I):
            self.rows.append([{"text": " ".join(data.split()), "links": []}])
        if self.in_cell and self.cell is not None:
            self.cell.append(data)

    def handle_endtag(self, tag):
        if tag in ("td", "th") and self.in_cell and self.row is not None:
            self.row.append({
                "text": " ".join(" ".join(self.cell or []).split()),
                "links": list(self.cell_links),
            })
            self.cell = None
            self.cell_links = []
            self.in_cell = False
        elif tag == "tr" and self.row is not None:
            if self.row:
                self.rows.append(self.row)
            self.row = None


def _cristalbus_service_from_link(links):
    for href in links or []:
        match = re.search(r"(?:[?&])Service=([^&]+)", href, re.I)
        if match:
            from urllib.parse import unquote
            return unquote(match.group(1)).strip()
    return ""


def _parse_cristalbus_history(html):
    parser = _CristalBusTableParser()
    parser.feed(html or "")
    result = {}
    current_vehicle = ""
    for row in parser.rows:
        cells = [cell.get("text", "").strip() for cell in row]
        if not cells:
            continue
        first = cells[0]
        if first.isdigit():
            current_vehicle = first
        service = _cristalbus_service_from_link(
            [href for cell in row for href in cell.get("links", [])]
        )
        if not service or not current_vehicle:
            continue
        times = [value for value in cells if re.fullmatch(r"\d{1,2}:\d{2}", value)]
        if len(times) < 2:
            continue
        model = cells[1] if len(cells) > 1 and cells[1] not in ("^", "") else ""
        result.setdefault(current_vehicle, []).append({
            "vehicleCode": current_vehicle,
            "vehicleService": service,
            "brigade": service,
            "model": model,
            "startTime": times[-2],
            "endTime": times[-1],
            "source": "CristalBUS",
        })
    return result


async def _load_cristalbus_history():
    global _cristalbus_history_cache, _cristalbus_history_loaded_at
    if _cristalbus_history_cache and time.time() - _cristalbus_history_loaded_at < 120:
        return _cristalbus_history_cache
    async with httpx.AsyncClient(
        timeout=httpx.Timeout(8.0, connect=3.0),
        follow_redirects=True,
        headers={"User-Agent": "Transportie/1.0", "Accept": "text/html"},
    ) as client:
        response = await client.get(CRISTALBUS_HISTORY_URL)
        response.raise_for_status()
        parsed = _parse_cristalbus_history(response.text)
    if parsed:
        _cristalbus_history_cache = parsed
        _cristalbus_history_loaded_at = time.time()
    return _cristalbus_history_cache


async def _refresh_cristalbus_history_background():
    global _cristalbus_history_task
    try:
        await _load_cristalbus_history()
    except Exception as error:
        print("[CRISTALBUS] history refresh failed: " + str(error)[:160])
    finally:
        _cristalbus_history_task = None


def _schedule_cristalbus_history_refresh():
    global _cristalbus_history_task
    if _cristalbus_history_task is None or _cristalbus_history_task.done():
        _cristalbus_history_task = asyncio.create_task(_refresh_cristalbus_history_background())


def _enrich_gdynia_vehicles_with_cristalbus(vehicles):
    for vehicle in vehicles:
        code = str(vehicle.get("vehicleCode") or "").strip()
        assignments = _cristalbus_history_cache.get(code) or []
        if not assignments:
            continue
        # The history page can contain multiple shifts for one vehicle.
        # Prefer the assignment whose time window currently contains local time.
        now = datetime.now(ZoneInfo("Europe/Warsaw")).strftime("%H:%M")
        current = next((item for item in assignments
                       if item.get("startTime", "99:99") <= now <= item.get("endTime", "00:00")),
                      assignments[-1])
        vehicle["vehicleService"] = current["vehicleService"]
        vehicle["officialBrigade"] = current["brigade"]
        vehicle["vehicleDutySource"] = "CristalBUS"
        vehicle["scheduledDutyStart"] = current.get("startTime")
        vehicle["scheduledDutyEnd"] = current.get("endTime")
        if current.get("model"):
            vehicle["vehicleModel"] = current["model"]
    return vehicles


async def _cristalbus_duty_schedule(service):
    service = str(service or "").strip()
    if not service:
        return {"courses": [], "count": 0, "source": "CristalBUS"}
    cached = _cristalbus_duty_cache.get(service)
    if cached and time.time() - cached.get("loaded_at", 0) < 300:
        return {**cached["data"], "cached": True}
    from urllib.parse import urlencode
    url = CRISTALBUS_TIMETABLE_URL + "?" + urlencode({"Service": service})
    async with httpx.AsyncClient(
        timeout=httpx.Timeout(12.0, connect=4.0),
        follow_redirects=True,
        headers={"User-Agent": "Transportie/1.0", "Accept": "text/html"},
    ) as client:
        response = await client.get(url)
        response.raise_for_status()
        parser = _CristalBusTableParser()
        parser.feed(response.text)

    courses = []
    current = None
    for row in parser.rows:
        cells = [cell.get("text", "").strip() for cell in row]
        row_text = " ".join(value for value in cells if value)
        heading = re.search(r"Kurs\s+nr\s*(\d+)(?:\s+ jako\s+([A-Za-z0-9-]+))?\s+do\s+(.+)", row_text, re.I)
        if heading:
            if current and current["stops"]:
                courses.append(current)
            current = {
                "order": heading.group(1),
                "routeShortName": heading.group(2) or "",
                "headsign": heading.group(3).strip(),
                "direction": heading.group(3).strip(),
                "stops": [],
            }
            continue
        if not current or len(cells) < 2:
            continue
        time_value = next((value for value in reversed(cells)
                           if re.fullmatch(r"\d{1,2}:\d{2}", value)), "")
        stop_name = next((value for value in cells
                          if value and not re.fullmatch(r"\d{1,2}:\d{2}", value)), "")
        if not stop_name or not time_value or stop_name.startswith("Kurs nr"):
            continue
        current["stops"].append({"name": stop_name, "time": time_value, "sequence": len(current["stops"]) + 1})
    if current and current["stops"]:
        courses.append(current)

    for course in courses:
        course["startTime"] = course["stops"][0]["time"]
        course["endTime"] = course["stops"][-1]["time"]
    result = {
        "date": datetime.now(ZoneInfo("Europe/Warsaw")).strftime("%Y-%m-%d"),
        "vehicleService": service,
        "brigade": service,
        "courses": courses,
        "count": len(courses),
        "source": "CristalBUS",
        "note": "Brygada i godziny pochodzą z CristalBUS; oficjalne identyfikatory przystanków i GPS nadal pochodzą z danych ZDiZ.",
    }
    _cristalbus_duty_cache[service] = {"loaded_at": time.time(), "data": result}
    if len(_cristalbus_duty_cache) > 100:
        oldest = sorted(_cristalbus_duty_cache, key=lambda key: _cristalbus_duty_cache[key]["loaded_at"])[:-100]
        for key in oldest:
            _cristalbus_duty_cache.pop(key, None)
    return result


async def _gdynia_live():
    global _gdynia_live_cache, _gdynia_live_loaded_at
    if _gdynia_live_cache is not None and time.time() - _gdynia_live_loaded_at < 12:
        return {**_gdynia_live_cache, "cached": True}
    try:
        # Najpierw pobieramy GPS; statyczny GTFS jest tylko dodatkiem do danych.
        async with httpx.AsyncClient(
            timeout=httpx.Timeout(18.0, connect=7.0),
            follow_redirects=True,
            headers={"Accept": "application/x-protobuf, application/octet-stream, application/json",
                     "User-Agent": "Transportie/1.0"},
        ) as client:
            response = await client.get(GDYNIA_VEHICLE_POSITIONS_URL)
            if response.status_code >= 400:
                response = await client.get(GDYNIA_VEHICLE_POSITIONS_LEGACY_URL)
            response.raise_for_status()
            payload = response.content

        vehicles_raw = []
        feed_timestamp = None
        if payload.lstrip().startswith(b"{"):
            raw = json.loads(payload.decode("utf-8-sig"))
            entities = raw.get("entity", raw.get("entities", [])) if isinstance(raw, dict) else []
            feed_timestamp = (raw.get("header") or {}).get("timestamp") if isinstance(raw, dict) else None
            for entity in entities if isinstance(entities, list) else []:
                if not isinstance(entity, dict) or entity.get("is_deleted") or entity.get("isDeleted"):
                    continue
                item = entity.get("vehicle") or entity.get("vehicle_position") or entity.get("vehiclePosition") or {}
                position, trip = item.get("position") or {}, item.get("trip") or {}
                descriptor = item.get("vehicle") or item.get("vehicle_descriptor") or {}
                vehicles_raw.append({
                    "vehicleCode": descriptor.get("label") or descriptor.get("id"),
                    "vehicleId": descriptor.get("id") or descriptor.get("label"),
                    "routeId": trip.get("route_id") or trip.get("routeId") or "",
                    "tripId": trip.get("trip_id") or trip.get("tripId") or "",
                    "lat": position.get("latitude"), "lon": position.get("longitude"),
                    "speed": position.get("speed"), "heading": position.get("bearing"),
                    "gpsTimestamp": item.get("timestamp"),
                })
        else:
            from google.transit import gtfs_realtime_pb2
            message = gtfs_realtime_pb2.FeedMessage()
            message.ParseFromString(payload)
            if message.HasField("header") and message.header.HasField("timestamp"):
                feed_timestamp = int(message.header.timestamp)
            for entity in message.entity:
                if not entity.HasField("vehicle"):
                    continue
                item = entity.vehicle
                if not item.HasField("position") or not item.HasField("vehicle"):
                    continue
                trip = item.trip if item.HasField("trip") else None
                position, descriptor = item.position, item.vehicle
                vehicles_raw.append({
                    "vehicleCode": descriptor.label or descriptor.id,
                    "vehicleId": descriptor.id or descriptor.label,
                    "routeId": trip.route_id if trip else "",
                    "tripId": trip.trip_id if trip else "",
                    "lat": position.latitude, "lon": position.longitude,
                    "speed": position.speed if position.HasField("speed") else None,
                    "heading": position.bearing if position.HasField("bearing") else None,
                    "gpsTimestamp": int(item.timestamp) if item.HasField("timestamp") else None,
                })

        # Nie blokuj mapy, jeżeli chwilowo nie da się pobrać statycznego GTFS.
        try:
            feed = await _gdynia_feed()
            route_names = {
                str(row.get("route_id")): str(row.get("route_short_name") or row.get("route_long_name") or row.get("route_id"))
                for row in feed.get("routes", [])
            }
            trip_lookup = feed.get("trips", {})
        except Exception as feed_error:
            print("[GDYNIA GTFS] Static feed unavailable; live GPS continues: " + str(feed_error)[:180])
            route_names, trip_lookup = {}, {}

        vehicles = []
        for item in vehicles_raw:
            code = str(item.get("vehicleCode") or item.get("vehicleId") or "").strip()
            try:
                lat, lon = float(item.get("lat")), float(item.get("lon"))
            except (TypeError, ValueError):
                continue
            if not code or not (54.35 <= lat <= 54.75 and 18.20 <= lon <= 18.70):
                continue
            route_id, trip_id = str(item.get("routeId") or ""), str(item.get("tripId") or "")
            trip_info = trip_lookup.get(trip_id, {})
            block_id = str(trip_info.get("block_id") or "").strip()
            speed = item.get("speed")
            try:
                speed = round(float(speed) * 3.6, 1) if speed is not None else None
            except (TypeError, ValueError):
                speed = None
            vehicles.append({
                **item,
                "vehicleCode": code, "vehicleId": str(item.get("vehicleId") or code),
                "routeId": route_id, "routeShortName": route_names.get(route_id, route_id or "—"),
                "tripId": trip_id, "vehicleService": ("GDYNIA-" + block_id) if block_id else "",
                "blockId": block_id, "headsign": str(trip_info.get("trip_headsign") or ""),
                "lat": lat, "lon": lon, "speed": speed,
                "delay": None, "delayInSeconds": None, "carrier": "ZKM Gdynia",
                "vehicleType": "AUTOBUS / TROLEJBUS",
                "generated": item.get("gpsTimestamp") or feed_timestamp, "sourceCity": "gdynia",
            })
        if not vehicles:
            raise ValueError("Oficjalny feed Gdyni odpowiedział, ale nie zawiera poprawnych pozycji pojazdów.")
        _schedule_cristalbus_history_refresh()
        _enrich_gdynia_vehicles_with_cristalbus(vehicles)
        result = {"lastUpdate": feed_timestamp, "vehicles": vehicles, "count": len(vehicles),
                  "source": "ZDiZ Gdynia GTFS-Realtime VehiclePositions"}
        _gdynia_live_cache, _gdynia_live_loaded_at = result, time.time()
        return result
    except Exception as error:
        if _gdynia_live_cache is not None and time.time() - _gdynia_live_loaded_at < 120:
            return {**_gdynia_live_cache, "cached": True, "stale": True}
        return JSONResponse(status_code=502, content={
            "lastUpdate": None, "vehicles": [], "count": 0,
            "source": "ZDiZ Gdynia GTFS-Realtime",
            "error": "Nie udało się pobrać GPS Gdyni: " + str(error)[:200],
        })

@app.get("/api/stops")
async def get_stops(refresh: bool = False, city: str = "gdansk"):
    """Serve city-specific stop locations from the official source."""
    if city == "gdynia":
        try:
            feed = await _gdynia_feed()
            stops = []
            for item in feed["stops"]:
                try:
                    lat, lon = float(item.get("stop_lat")), float(item.get("stop_lon"))
                except (TypeError, ValueError):
                    continue
                if not (54.35 <= lat <= 54.75 and 18.20 <= lon <= 18.70):
                    continue
                sid = str(item.get("stop_id") or "").strip()
                if not sid:
                    continue
                stops.append({"stopId": sid, "stopName": str(item.get("stop_name") or "Przystanek"),
                              "stopCode": str(item.get("stop_code") or ""),
                              "subName": str(item.get("platform_code") or item.get("stop_code") or ""),
                              "lat": lat, "lon": lon, "isOnDemand": False})
            return {"stops": stops, "count": len(stops), "cached": time.time() - feed["loaded_at"] > 0,
                    "source": "ZDiZ Gdynia GTFS"}
        except Exception as error:
            return JSONResponse(status_code=502, content={"stops": [], "error": "Nie udało się pobrać przystanków Gdyni: " + str(error)[:200]})
    global _gdansk_stops_cache, _gdansk_stops_loaded_at

    # A cached copy is much faster than downloading and decoding the large CKAN file.
    cache_age = time.time() - _gdansk_stops_loaded_at
    if _gdansk_stops_cache and not refresh and cache_age < 43200:
        return {"stops": _gdansk_stops_cache, "cached": True, "source": "official-stopsingdansk.json"}

    async with _gdansk_stops_lock:
        # Another request may have refreshed the feed while this one waited.
        cache_age = time.time() - _gdansk_stops_loaded_at
        if _gdansk_stops_cache and not refresh and cache_age < 43200:
            return {"stops": _gdansk_stops_cache, "cached": True, "source": "official-stopsingdansk.json"}

        try:
            async with httpx.AsyncClient(
                timeout=httpx.Timeout(25.0, connect=6.0),
                follow_redirects=True,
            ) as client:
                response = await client.get(
                    STOPS_GDANSK_URL,
                    headers={"Accept": "application/json", "User-Agent": "Transportie-ZTM/1.0"},
                )
                response.raise_for_status()
                raw = response.json()

            records = []
            queue = [raw]
            queue_index = 0
            while queue_index < len(queue):
                node = queue[queue_index]
                queue_index += 1
                if isinstance(node, list):
                    if node and all(isinstance(x, dict) for x in node):
                        if any(("stopId" in x or "stop_id" in x) for x in node):
                            records.extend(node)
                        else:
                            queue.extend(node)
                    else:
                        queue.extend(x for x in node if isinstance(x, (dict, list)))
                elif isinstance(node, dict):
                    stops_list = node.get("stops")
                    if isinstance(stops_list, list):
                        queue.append(stops_list)
                    else:
                        for key in ("results", "data", "items", "records"):
                            value = node.get(key)
                            if isinstance(value, (dict, list)):
                                queue.append(value)
                        if not any(isinstance(node.get(k), (dict, list)) for k in ("stops", "results", "data", "items", "records")):
                            queue.extend(value for value in node.values() if isinstance(value, (dict, list)))

            normalized = []
            used = set()
            demand_fields = (
                "onDemand", "isOnDemand", "requestStop", "request_stop",
                "stopOnRequest", "stop_on_request", "stopType", "stop_type",
                "noteSymbol", "noteDescription",
            )
            for item in records:
                sid = item.get("stopId", item.get("stop_id", item.get("id")))
                lat = item.get("stopLat", item.get("stop_lat", item.get("lat", item.get("latitude"))))
                lon = item.get("stopLon", item.get("stop_lon", item.get("lon", item.get("longitude"))))
                try:
                    lat, lon = float(lat), float(lon)
                except (TypeError, ValueError):
                    continue
                if sid is None or not (53.8 <= lat <= 54.8 and 18.0 <= lon <= 19.2):
                    continue
                sid = str(sid)
                if sid in used:
                    continue
                used.add(sid)
                demand_values = [item.get(field) for field in demand_fields if item.get(field) is not None]
                demand_text = " ".join(str(value).strip().lower() for value in demand_values)
                is_on_demand = any(
                    value is True or str(value).strip().lower() in ("1", "true", "yes", "tak")
                    for value in demand_values
                ) or any(marker in demand_text for marker in (
                    "n/ż", "n/z", "na żądanie", "na zadanie", "on demand", "on-demand"
                ))
                normalized_stop = {
                    "stopId": sid,
                    "stopName": str(item.get("stopName") or item.get("stopDesc") or item.get("stop_name") or item.get("name") or "Przystanek"),
                    "stopCode": str(item.get("stopCode") or item.get("stop_code") or ""),
                    "subName": str(item.get("subName") or item.get("sub_name") or ""),
                    "lat": lat,
                    "lon": lon,
                    "isOnDemand": is_on_demand,
                }
                for field in demand_fields:
                    if item.get(field) is not None:
                        normalized_stop[field] = item.get(field)
                normalized.append(normalized_stop)

            if not normalized:
                raise ValueError("Oficjalny zasób ZTM nie zwrócił rozpoznawalnych przystanków Gdańska.")

            _gdansk_stops_cache = normalized
            _gdansk_stops_loaded_at = time.time()
            return {"stops": _gdansk_stops_cache, "cached": False, "source": "official-stopsingdansk.json"}
        except Exception as error:
            # Never replace a valid map with an empty list because CKAN timed out.
            if _gdansk_stops_cache:
                return {
                    "stops": _gdansk_stops_cache,
                    "cached": True,
                    "stale": True,
                    "warning": "ZTM chwilowo nie odpowiada; wyświetlam ostatnie zapisane przystanki.",
                    "source": "official-stopsingdansk.json",
                }
            return JSONResponse(status_code=502, content={
                "stops": [], "error": str(error)[:250], "source": "official-stopsingdansk.json"
            })


@app.get("/api/vehicle-route/{route_id}/{trip_id}")
async def get_vehicle_route(route_id: str, trip_id: str, lat: float = None, lon: float = None, delay: float = None, vehicle_service: str = None, scheduled_trip_start_time: str = None, city: str = "gdansk"):
    """Return the ordered passenger stops and timetable times for the exact live trip."""
    if city == "gdynia":
        try:
            feed = await _gdynia_feed()
            live_trip_id = str(trip_id or "").strip()
            static_trip_id = live_trip_id
            trip = feed["trips"].get(static_trip_id)
            if not trip and live_trip_id:
                match = next(((key, row) for key, row in feed["trips"].items()
                              if str(key).endswith(live_trip_id) or live_trip_id.endswith(str(key))), None)
                if match:
                    static_trip_id, trip = match

            # GTFS-Realtime sometimes identifies the vehicle's block rather than
            # the static trip. Resolve the current trip from vehicle_service/block_id.
            wanted_block = str(vehicle_service or "").strip()
            if wanted_block.startswith("GDYNIA-"):
                wanted_block = wanted_block[len("GDYNIA-"):]
            if not wanted_block and live_trip_id:
                wanted_block = live_trip_id
            if wanted_block and (
                not trip or str(trip.get("block_id") or "").strip() != wanted_block
            ):
                now = datetime.now(ZoneInfo("Europe/Warsaw"))
                active, has_calendar = _gdynia_active_services(now)
                candidates = {
                    key: row for key, row in feed["trips"].items()
                    if str(row.get("block_id") or "").strip() == wanted_block
                    and (not has_calendar or str(row.get("service_id", "")) in active)
                    and (not route_id or str(route_id) in ("gdynia", "None", "")
                         or str(row.get("route_id") or "") == str(route_id))
                }
                # If today's calendar has no matching block, still use the
                # GTFS block assignment; live vehicles can outlast feed calendars.
                if not candidates:
                    candidates = {
                        key: row for key, row in feed["trips"].items()
                        if str(row.get("block_id") or "").strip() == wanted_block
                        and (not route_id or str(route_id) in ("gdynia", "None", "")
                             or str(row.get("route_id") or "") == str(route_id))
                    }
                trip_rows = {}
                for row in _gdynia_iter_table("stop_times.txt"):
                    tid = str(row.get("trip_id", ""))
                    if tid in candidates:
                        trip_rows.setdefault(tid, []).append(row)
                now_minutes = now.hour * 60 + now.minute
                def trip_distance(item):
                    tid, rows = item
                    rows.sort(key=lambda x: int(x.get("stop_sequence") or 0))
                    first = _gdynia_clock(rows[0].get("departure_time") or rows[0].get("arrival_time")) if rows else ""
                    last = _gdynia_clock(rows[-1].get("arrival_time") or rows[-1].get("departure_time")) if rows else ""
                    def mins(value):
                        try:
                            h, m = map(int, value.split(":")[:2])
                            return h * 60 + m
                        except Exception:
                            return 10**9
                    a, b = mins(first), mins(last)
                    distance = 0 if a <= now_minutes <= b else min(abs(now_minutes-a), abs(now_minutes-b))
                    return distance, a
                chosen = min(trip_rows.items(), key=trip_distance, default=None)
                if chosen:
                    static_trip_id = chosen[0]
                    trip = candidates.get(static_trip_id)

            # Realtime trip IDs may not exist in static GTFS and can lack a block_id.
            # Resolve the current run by route and timetable window as a fallback.
            if not trip and route_id and str(route_id) not in ("gdynia", "None", ""):
                route_candidates = {key: row for key, row in feed["trips"].items()
                                    if str(row.get("route_id") or "") == str(route_id)}
                route_rows = {}
                for row in _gdynia_iter_table("stop_times.txt"):
                    tid = str(row.get("trip_id", ""))
                    if tid in route_candidates:
                        route_rows.setdefault(tid, []).append(row)
                now_route = datetime.now(ZoneInfo("Europe/Warsaw"))
                now_minutes_route = now_route.hour * 60 + now_route.minute
                def route_trip_distance(item):
                    tid, rows = item
                    rows.sort(key=lambda x: int(x.get("stop_sequence") or 0))
                    def minute_value(row, fields):
                        value = next((row.get(field) for field in fields if row.get(field)), "")
                        try:
                            hh, mm = map(int, str(value).split(":")[:2])
                            return hh * 60 + mm
                        except Exception:
                            return 10**9
                    first = minute_value(rows[0], ("departure_time", "arrival_time")) if rows else 10**9
                    last = minute_value(rows[-1], ("arrival_time", "departure_time")) if rows else 10**9
                    distance = 0 if first <= now_minutes_route <= last else min(abs(now_minutes_route-first), abs(now_minutes_route-last))
                    return distance, abs(now_minutes_route-first)
                route_choice = min(route_rows.items(), key=route_trip_distance, default=None)
                if route_choice:
                    static_trip_id = route_choice[0]
                    trip = route_candidates.get(static_trip_id)

            if not trip and vehicle_service and not str(vehicle_service).startswith("GDYNIA-"):
                # The live vehicle may have a CristalBUS duty assignment rather than a GTFS block.
                # Use that public duty timetable as a fallback for the vehicle-card route.
                cristal = await _cristalbus_duty_schedule(str(vehicle_service).strip())
                cristal_courses = cristal.get("courses", [])
                if cristal_courses:
                    route_name = next((str(row.get("route_short_name") or "")
                                       for row in feed.get("routes", [])
                                       if str(row.get("route_id") or "") == str(route_id)), "")
                    matching = [course for course in cristal_courses
                                if route_name and str(course.get("routeShortName") or "") == route_name]
                    options = matching or cristal_courses
                    now_clock = datetime.now(ZoneInfo("Europe/Warsaw")).strftime("%H:%M")
                    def clock_minutes(value):
                        try:
                            hour, minute = map(int, str(value).split(":")[:2])
                            return hour * 60 + minute
                        except (TypeError, ValueError):
                            return 10**9
                    def course_distance(course):
                        start = str(course.get("startTime") or "99:99")
                        end = str(course.get("endTime") or "00:00")
                        if start <= now_clock <= end:
                            return (0, start)
                        return (min(abs(clock_minutes(now_clock) - clock_minutes(start)),
                                    abs(clock_minutes(now_clock) - clock_minutes(end))), start)
                    chosen_course = min(options, key=course_distance)
                    fallback_stops = []
                    for index, stop in enumerate(chosen_course.get("stops", []), 1):
                        clock = str(stop.get("time") or "")
                        fallback_stops.append({
                            "stopId": "", "code": "", "name": str(stop.get("name") or "Przystanek"),
                            "time": clock, "scheduledTime": clock, "estimatedTime": clock,
                            "sequence": index, "lat": None, "lon": None, "isOnDemand": False,
                        })
                    if fallback_stops:
                        return {"stops": fallback_stops, "count": len(fallback_stops),
                                "currentIndex": 0, "source": "CristalBUS · rozkład brygady",
                                "direction": chosen_course.get("direction", "")}
            if not trip:
                return {"stops": [], "count": 0, "source": "ZDiZ Gdynia GTFS",
                        "error": "Nie udało się dopasować aktywnego kursu do bloku pojazdu."}
            stop_lookup = {str(row.get("stop_id", "")): row for row in feed.get("stops", [])}
            rows = []
            for row in _gdynia_iter_table("stop_times.txt"):
                if str(row.get("trip_id", "")) != str(static_trip_id):
                    continue
                sid = str(row.get("stop_id", ""))
                stop = stop_lookup.get(sid, {})
                clock = _gdynia_clock(row.get("departure_time") or row.get("arrival_time"))
                try:
                    stop_lat = float(stop.get("stop_lat")) if stop.get("stop_lat") not in (None, "") else None
                    stop_lon = float(stop.get("stop_lon")) if stop.get("stop_lon") not in (None, "") else None
                except (TypeError, ValueError):
                    stop_lat = stop_lon = None
                rows.append({
                    "stopId": sid, "code": str(stop.get("stop_code") or ""),
                    "name": str(stop.get("stop_name") or "Przystanek"),
                    "time": clock, "scheduledTime": clock, "estimatedTime": clock,
                    "sequence": int(row.get("stop_sequence") or 0),
                    "lat": stop_lat, "lon": stop_lon, "isOnDemand": False,
                })
            rows.sort(key=lambda item: item["sequence"])
            if not rows:
                return {"stops": [], "count": 0, "source": "ZDiZ Gdynia GTFS",
                        "error": "Dopasowany kurs nie ma przystanków w stop_times.txt."}
            # Wyznacz rzeczywisty postęp pojazdu na trasie z bieżącego GPS.
            # Wcześniej Gdynia zawsze zwracała currentIndex=0, więc busik w karcie
            # pozostawał przy pierwszym przystanku mimo aktualizowanej pozycji GPS.
            current_index = 0.0
            gps_distance_m = None
            if lat is not None and lon is not None and len(rows) > 1:
                earth_radius = 6371000.0
                reference_lat = math.radians(float(lat))
                gps_lon = math.radians(float(lon))
                gps_lat = math.radians(float(lat))
                projected = []
                for stop in rows:
                    if stop.get("lat") is None or stop.get("lon") is None:
                        projected.append(None)
                        continue
                    stop_lat = math.radians(float(stop["lat"]))
                    stop_lon = math.radians(float(stop["lon"]))
                    x = earth_radius * math.cos(reference_lat) * (stop_lon - gps_lon)
                    y = earth_radius * (stop_lat - gps_lat)
                    projected.append((x, y))
                best = None
                for index in range(len(projected) - 1):
                    a_point, b_point = projected[index], projected[index + 1]
                    if a_point is None or b_point is None:
                        continue
                    ax, ay = a_point
                    bx, by = b_point
                    dx, dy = bx - ax, by - ay
                    length_squared = dx * dx + dy * dy
                    fraction = 0.0 if length_squared <= 0.01 else max(
                        0.0, min(1.0, -(ax * dx + ay * dy) / length_squared)
                    )
                    nearest_x = ax + fraction * dx
                    nearest_y = ay + fraction * dy
                    distance = math.hypot(nearest_x, nearest_y)
                    if best is None or distance < best[0]:
                        best = (distance, index + fraction)
                if best is not None:
                    gps_distance_m = round(best[0], 1)
                    # Nie przesuwaj busika po kursie, jeśli GPS jest daleko od
                    # dopasowanej trasy – to zwykle oznacza błędny trip/variant.
                    if best[0] <= 1500:
                        current_index = best[1]
                elif all(point is None for point in projected):
                    current_index = 0.0
            return {"stops": rows, "count": len(rows), "currentIndex": current_index,
                    "gpsMatched": gps_distance_m is not None and gps_distance_m <= 1500,
                    "gpsDistanceMeters": gps_distance_m,
                    "tripId": static_trip_id, "blockId": str(trip.get("block_id") or ""),
                    "source": "ZDiZ Gdynia GTFS + live GPS projection"}
        except Exception as error:
            print("[GDYNIA ROUTE] " + repr(error))
            return JSONResponse(status_code=502, content={"stops": [], "error": "Nie udało się pobrać trasy pojazdu Gdyni: " + str(error)[:180]})
    global _stops_in_trips_cache, _stops_in_trips_loaded_at, _stops_cache, _stops_loaded_at
    try:
        async with httpx.AsyncClient(timeout=httpx.Timeout(22.0, connect=5.0), follow_redirects=True) as client:
            need_trip_stops = not _stops_in_trips_cache or time.time() - _stops_in_trips_loaded_at > 86400
            need_stops = not _stops_cache or time.time() - _stops_loaded_at > 86400

            async def fetch_trip_stops():
                response = await client.get(STOPS_IN_TRIPS_URL)
                response.raise_for_status()
                raw = response.json()
                records = raw if isinstance(raw, list) else []
                if isinstance(raw, dict):
                    records = raw.get("stopsInTrip") or raw.get("results") or raw.get("data") or []
                    if not records:
                        dated = [(key, value.get("stopsInTrip")) for key, value in raw.items()
                                 if isinstance(value, dict) and isinstance(value.get("stopsInTrip"), list)]
                        if dated:
                            records = sorted(dated, key=lambda entry: entry[0])[-1][1]
                return _trim_records_in_place(records, _STOPS_IN_TRIPS_FIELDS)

            async def fetch_stops():
                response = await client.get(STOPS_URL)
                response.raise_for_status()
                raw = response.json()
                records = raw if isinstance(raw, list) else []
                if isinstance(raw, dict):
                    records = raw.get("stops") or raw.get("results") or raw.get("data") or []
                    if not records:
                        dated = [(key, value.get("stops")) for key, value in raw.items()
                                 if isinstance(value, dict) and isinstance(value.get("stops"), list)]
                        if dated:
                            records = sorted(dated, key=lambda entry: entry[0])[-1][1]
                return _trim_records_in_place(records, _STOPS_FIELDS)

            tasks = []
            if need_trip_stops:
                tasks.append(fetch_trip_stops())
            if need_stops:
                tasks.append(fetch_stops())
            if tasks:
                loaded = await asyncio.gather(*tasks)
                offset = 0
                if need_trip_stops:
                    _stops_in_trips_cache = loaded[offset]
                    _stops_in_trips_loaded_at = time.time()
                    offset += 1
                if need_stops:
                    _stops_cache = loaded[offset]
                    _stops_loaded_at = time.time()

        stop_lookup = {}
        for stop in _stops_cache:
            if not isinstance(stop, dict):
                continue
            sid = stop.get("stopId", stop.get("stop_id", stop.get("id")))
            if sid is None:
                continue
            try:
                stop_lat = float(stop.get("stopLat", stop.get("stop_lat", stop.get("lat", stop.get("latitude")))))
                stop_lon = float(stop.get("stopLon", stop.get("stop_lon", stop.get("lon", stop.get("longitude")))))
            except (TypeError, ValueError):
                stop_lat, stop_lon = None, None
            demand_fields = (
                "onDemand", "isOnDemand", "requestStop", "request_stop",
                "stopOnRequest", "stop_on_request", "stopType", "stop_type",
                "noteSymbol", "noteDescription",
            )
            demand_values = [stop.get(field) for field in demand_fields if stop.get(field) is not None]
            demand_text = " ".join(str(value).strip().lower() for value in demand_values)
            is_on_demand = any(
                value is True or str(value).strip().lower() in ("1", "true", "yes", "tak")
                for value in demand_values
            ) or any(marker in demand_text for marker in (
                "n/ż", "n/z", "na żądanie", "na zadanie", "on demand", "on-demand"
            ))
            stop_lookup[str(sid)] = {
                "stopId": str(sid),
                "name": stop.get("stopName") or stop.get("stopDesc") or stop.get("stop_name") or stop.get("name") or "Przystanek",
                "code": stop.get("subName") or stop.get("stopCode") or "",
                "lat": stop_lat,
                "lon": stop_lon,
                "isOnDemand": is_on_demand,
            }

        # ZTM publishes routeId/tripId as integer identifiers, while the
        # realtime feed can expose the same values as strings (or as "123.0").
        # Normalize both API naming styles before matching the exact variant.
        def _norm_gtfs_id(value):
            if value is None:
                return ""
            value = str(value).strip()
            if value.endswith(".0") and value[:-2].lstrip("-").isdigit():
                value = value[:-2]
            return value

        wanted_route_id = _norm_gtfs_id(route_id)
        wanted_trip_id = _norm_gtfs_id(trip_id)
        matches = [
            row for row in _stops_in_trips_cache
            if isinstance(row, dict)
            and _norm_gtfs_id(row.get("routeId", row.get("route_id"))) == wanted_route_id
            and _norm_gtfs_id(row.get("tripId", row.get("trip_id"))) == wanted_trip_id
        ]
        matches.sort(key=lambda row: int(row.get("stopSequence", row.get("stop_sequence")) or 0))

        # Match timetable to the live vehicle, tolerating different tripId formats.
        scheduled_by_stop = {}
        scheduled_by_sequence = {}
        demand_by_stop = {}
        demand_by_sequence = {}
        schedule_row_count = 0
        schedule_match = "none"
        schedule_diagnostics = {
            "date": datetime.now(ZoneInfo("Europe/Warsaw")).strftime("%Y-%m-%d"),
            "tripStops": len(matches),
            "routeRows": 0,
            "tripRows": 0,
            "serviceRows": 0,
            "tripIds": [],
            "sampleKeys": [],
            "sampleRows": [],
            "error": None,
        }
        trip_schedule = []
        route_schedule = []
        try:
            today = datetime.now(ZoneInfo("Europe/Warsaw")).strftime("%Y-%m-%d")
            cache_key = today + ":" + str(route_id)
            cached = _stop_times_cache.get(cache_key)
            if not cached or time.time() - cached.get("loaded_at", 0) > 1800:
                schedule_records = []
                last_error = None
                for base_url in ("https://ckan2.multimediagdansk.pl/stopTimes", "http://ckan2.multimediagdansk.pl/stopTimes"):
                    try:
                        schedule_response = await client.get(base_url, params={"date": today, "routeId": route_id})
                        schedule_response.raise_for_status()
                        schedule_raw = schedule_response.json()
                        if isinstance(schedule_raw, list):
                            schedule_records = schedule_raw
                        elif isinstance(schedule_raw, dict):
                            candidate = schedule_raw.get("stopTimes") or schedule_raw.get("stop_times") or schedule_raw.get("results") or schedule_raw.get("data") or []
                            if isinstance(candidate, dict):
                                candidate = candidate.get("stopTimes") or candidate.get("stop_times") or candidate.get("results") or []
                            if not candidate:
                                for value in schedule_raw.values():
                                    if isinstance(value, dict):
                                        candidate = value.get("stopTimes") or value.get("stop_times") or value.get("results") or []
                                        if candidate:
                                            break
                            schedule_records = candidate if isinstance(candidate, list) else []
                        break
                    except Exception as fetch_error:
                        last_error = fetch_error
                if not schedule_records and last_error:
                    raise last_error
                _store_stop_times_cache(cache_key, schedule_records)
                cached = _stop_times_cache[cache_key]

            schedule_rows = [item for item in cached.get("records", []) if isinstance(item, dict)]
            schedule_row_count = len(schedule_rows)
            if schedule_rows:
                schedule_diagnostics["sampleKeys"] = sorted(schedule_rows[0].keys())[:30]
                schedule_diagnostics["sampleRows"] = [
                    {key: item.get(key) for key in ("routeId", "tripId", "stopId", "stopSequence", "departureTime", "arrivalTime", "busServiceName", "vehicleService")}
                    for item in schedule_rows[:3]
                ]
            def norm_id(value):
                return str(value).strip().replace(".0", "") if value is not None else ""
            route_schedule = [item for item in schedule_rows if norm_id(item.get("routeId") or item.get("route_id")) == norm_id(route_id)]
            trip_schedule = [item for item in route_schedule if norm_id(item.get("tripId") or item.get("trip_id")) == norm_id(trip_id)]
            if not trip_schedule:
                trip_schedule = [item for item in schedule_rows if norm_id(item.get("tripId") or item.get("trip_id")) == norm_id(trip_id)]
            route_stop_ids = {norm_id(row.get("stopId") or row.get("stop_id")) for row in matches}
            schedule_diagnostics["routeRows"] = len(route_schedule)
            if route_schedule:
                schedule_diagnostics["sampleRows"] = [
                    {key: item.get(key) for key in ("routeId", "tripId", "stopId", "stopSequence", "departureTime", "arrivalTime", "busServiceName", "vehicleService")}
                    for item in route_schedule[:5]
                ]
            schedule_diagnostics["tripRows"] = len(trip_schedule)
            if vehicle_service:
                # Najpierw ograniczamy dane do wariantu GPS (tripId), dopiero potem
                # do zadania pojazdu (vehicleService). Filtrowanie po samym
                # vehicleService mieszało kursy jadące różnymi wariantami tej samej linii.
                service_rows = [
                    item for item in trip_schedule
                    if norm_id(item.get("busServiceName") or item.get("bus_service_name") or item.get("vehicleService") or item.get("vehicle_service")) == norm_id(vehicle_service)
                ]
                schedule_diagnostics["serviceRows"] = len(service_rows)
                if service_rows:
                    # vehicleService identifies the vehicle's duty; "order" separates
                    # individual runs within that duty. GPS scheduledTripStartTime
                    # selects the exact run instead of mixing every run on the variant.
                    service_groups = {}
                    for item in service_rows:
                        service_groups.setdefault(norm_id(item.get("order")), []).append(item)
                    if scheduled_trip_start_time and service_groups:
                        try:
                            gps_start = datetime.fromisoformat(str(scheduled_trip_start_time).replace("Z", "+00:00"))
                            if gps_start.tzinfo is not None:
                                gps_start = gps_start.astimezone(ZoneInfo("Europe/Warsaw"))
                            gps_seconds = gps_start.hour * 3600 + gps_start.minute * 60 + gps_start.second

                            def run_start_seconds(group):
                                first = min(group, key=lambda item: int(item.get("stopSequence") or item.get("stop_sequence") or 0))
                                raw_value = first.get("departureTime") or first.get("departure_time") or first.get("arrivalTime") or first.get("arrival_time")
                                parsed = datetime.fromisoformat(str(raw_value).replace("Z", "+00:00"))
                                return parsed.hour * 3600 + parsed.minute * 60 + parsed.second

                            def start_distance(group):
                                seconds = run_start_seconds(group)
                                diff = abs(seconds - gps_seconds)
                                return min(diff, abs(diff - 86400), abs(diff + 86400))

                            best_group = min(service_groups.values(), key=start_distance)
                            trip_schedule = best_group
                            schedule_match = "vehicleService+scheduledTripStartTime"
                        except (TypeError, ValueError, OverflowError):
                            if not trip_schedule and len(service_groups) == 1:
                                trip_schedule = next(iter(service_groups.values()))
                                schedule_match = "vehicleService(uniqueOrder)"
                    elif not trip_schedule and len(service_groups) == 1:
                        trip_schedule = next(iter(service_groups.values()))
                        schedule_match = "vehicleService(uniqueOrder)"
                    elif not trip_schedule:
                        ranked_service = sorted(
                            service_groups.values(),
                            key=lambda group: len(route_stop_ids.intersection({norm_id(item.get("stopId") or item.get("stop_id")) for item in group})),
                            reverse=True,
                        )
                        if ranked_service:
                            best_service = ranked_service[0]
                            overlap = route_stop_ids.intersection({norm_id(item.get("stopId") or item.get("stop_id")) for item in best_service})
                            if overlap:
                                trip_schedule = best_service
                                schedule_match = "vehicleService+stopOverlap"
            if trip_schedule and schedule_match == "none":
                schedule_match = "tripId"
            # If stopsInTrip did not contain this live trip, resolve the run
            # from stopTimes using the vehicle duty and the GPS start timestamp.
            if not trip_schedule and vehicle_service:
                service_rows = [
                    item for item in route_schedule
                    if norm_id(item.get("busServiceName") or item.get("bus_service_name") or item.get("vehicleService") or item.get("vehicle_service")) == norm_id(vehicle_service)
                ]
                service_groups = {}
                for item in service_rows:
                    service_groups.setdefault(norm_id(item.get("order")), []).append(item)
                if service_groups:
                    chosen_group = None
                    if scheduled_trip_start_time:
                        try:
                            gps_start = datetime.fromisoformat(str(scheduled_trip_start_time).replace("Z", "+00:00"))
                            if gps_start.tzinfo is not None:
                                gps_start = gps_start.astimezone(ZoneInfo("Europe/Warsaw"))
                            gps_seconds = gps_start.hour * 3600 + gps_start.minute * 60 + gps_start.second
                            def group_start_seconds(group):
                                first = min(group, key=lambda item: int(item.get("stopSequence") or item.get("stop_sequence") or 0))
                                raw = first.get("departureTime") or first.get("departure_time") or first.get("arrivalTime") or first.get("arrival_time")
                                parsed = datetime.fromisoformat(str(raw).replace("Z", "+00:00"))
                                return parsed.hour * 3600 + parsed.minute * 60 + parsed.second
                            def group_distance(group):
                                diff = abs(group_start_seconds(group) - gps_seconds)
                                return min(diff, abs(diff - 86400), abs(diff + 86400))
                            chosen_group = min(service_groups.values(), key=group_distance)
                            schedule_match = "vehicleService+scheduledTripStartTimeFallback"
                        except (TypeError, ValueError, OverflowError):
                            chosen_group = None
                    if chosen_group is None and len(service_groups) == 1:
                        chosen_group = next(iter(service_groups.values()))
                        schedule_match = "vehicleServiceFallback"
                    if chosen_group:
                        trip_schedule = chosen_group

            if not trip_schedule and route_schedule:
                grouped = {}
                for item in route_schedule:
                    key = norm_id(item.get("tripId") or item.get("trip_id"))
                    grouped.setdefault(key, []).append(item)
                ranked = sorted(
                    grouped.values(),
                    key=lambda group: len(route_stop_ids.intersection({norm_id(item.get("stopId") or item.get("stop_id")) for item in group})),
                    reverse=True,
                )
                if ranked:
                    best = ranked[0]
                    overlap = route_stop_ids.intersection({norm_id(item.get("stopId")) for item in best})
                    if overlap:
                        trip_schedule = best
                        schedule_match = "bestStopSequence"
            schedule_diagnostics["tripIds"] = sorted({norm_id(item.get("tripId") or item.get("trip_id")) for item in route_schedule if norm_id(item.get("tripId") or item.get("trip_id"))})[:8]
            demand_by_stop = {}
            demand_by_sequence = {}
            for item in trip_schedule:
                sid = norm_id(item.get("stopId") or item.get("stop_id"))
                value = (item.get("departureTime") or item.get("arrivalTime") or
                         item.get("departure_time") or item.get("arrival_time") or
                         item.get("departure") or item.get("arrival") or item.get("time"))
                if sid and value:
                    scheduled_by_stop[sid] = value
                sequence = norm_id(item.get("stopSequence") or item.get("stop_sequence"))
                if sequence and value:
                    scheduled_by_sequence[sequence] = value
                # ZTM's stopTimes notes are trip-specific; use them instead of
                # relying only on the global stop catalogue (which misses night lines).
                if sid:
                    demand_by_stop[sid] = _is_on_demand_stop(item)
                if sequence:
                    demand_by_sequence[sequence] = _is_on_demand_stop(item)
        except Exception as schedule_error:
            scheduled_by_stop = {}
            scheduled_by_sequence = {}
            schedule_match = "error: " + str(schedule_error)[:120]
            schedule_diagnostics["error"] = str(schedule_error)[:220]

        # Final fallback: resolve the exact static GTFS trip and read its
        # stop_times directly when the live API feeds do not contain this trip.
        if not matches and not trip_schedule and wanted_trip_id:
            try:
                gtfs_stops, gtfs_trips = await asyncio.gather(_gdansk_gtfs_table("stops.txt"), _gdansk_gtfs_table("trips.txt"))
                static_trip = next((item for item in gtfs_trips if _norm_gtfs_id(item.get("trip_id")) == wanted_trip_id and (not wanted_route_id or _norm_gtfs_id(item.get("route_id")) == wanted_route_id)), None)
                if static_trip and _gtfs_feed_bytes:
                    names = {_norm_gtfs_id(item.get("stop_id")): str(item.get("stop_name") or "Przystanek") for item in gtfs_stops}
                    static_rows = []
                    with zipfile.ZipFile(io.BytesIO(_gtfs_feed_bytes)) as gtfs_zip:
                        filename = next((name for name in gtfs_zip.namelist() if name == "stop_times.txt" or name.endswith("/stop_times.txt")), None)
                        if filename:
                            with gtfs_zip.open(filename) as raw:
                                for item in csv.DictReader(io.TextIOWrapper(raw, encoding="utf-8-sig", newline="")):
                                    if _norm_gtfs_id(item.get("trip_id")) != wanted_trip_id:
                                        continue
                                    sid = _norm_gtfs_id(item.get("stop_id"))
                                    try: sequence = int(float(item.get("stop_sequence") or 0))
                                    except (TypeError, ValueError): sequence = 0
                                    clock = str(item.get("departure_time") or item.get("arrival_time") or "").strip()
                                    static_rows.append({"stopId":sid,"stopSequence":sequence,"passenger":True,"_name":names.get(sid,"Przystanek"),"_time":clock[:5] if clock else None})
                    static_rows.sort(key=lambda item:item["stopSequence"])
                    if static_rows:
                        matches = static_rows
                        for item in static_rows:
                            sid=item["stopId"]
                            if item.get("_time"):
                                scheduled_by_stop[sid]=item["_time"]
                                scheduled_by_sequence[str(item["stopSequence"])]=item["_time"]
                            stop_lookup.setdefault(sid,{"stopId":sid,"name":item["_name"],"code":"","lat":None,"lon":None,"isOnDemand":False})
                        schedule_match="exactStaticGTFS-tripId"
            except Exception as gtfs_fallback_error:
                schedule_diagnostics["gtfsFallbackError"]=str(gtfs_fallback_error)[:180]

        # Last-resort route source: stopTimes itself carries the ordered
        # stop IDs for each trip/duty, so the route card must not stay empty
        # merely because the separate stopsInTrip feed is incomplete.
        if not matches and trip_schedule:
            matches = [
                {
                    "stopId": item.get("stopId", item.get("stop_id")),
                    "stopSequence": item.get("stopSequence", item.get("stop_sequence")),
                    "passenger": True,
                }
                for item in trip_schedule
                if item.get("stopId", item.get("stop_id")) is not None
            ]
            matches.sort(key=lambda row: int(row.get("stopSequence") or 0))

        # Some realtime stop records contain IDs but no usable names.
        # Resolve those IDs against the official GTFS stops table rather than
        # exposing the generic "Przystanek" placeholder in the route card.
        gtfs_stop_names = {}
        if matches and any(
            not stop_lookup.get(_norm_gtfs_id(row.get("stopId", row.get("stop_id"))), {}).get("name")
            or str(stop_lookup.get(_norm_gtfs_id(row.get("stopId", row.get("stop_id"))), {}).get("name") or "").strip().casefold() == "przystanek"
            for row in matches
        ):
            try:
                gtfs_stop_rows = await _gdansk_gtfs_table("stops.txt")
                gtfs_stop_names = {
                    _norm_gtfs_id(item.get("stop_id")): str(item.get("stop_name") or "").strip()
                    for item in gtfs_stop_rows
                    if item.get("stop_id") and item.get("stop_name")
                }
            except Exception as gtfs_names_error:
                schedule_diagnostics["stopNamesFallbackError"] = str(gtfs_names_error)[:160]

        result = []
        for row in matches:
            if row.get("passenger") is False:
                continue
            sid = str(row.get("stopId", row.get("stop_id", ""))).strip()
            normalized_sid = _norm_gtfs_id(sid)
            stop = stop_lookup.get(sid) or stop_lookup.get(normalized_sid) or {"stopId": sid, "name": "", "code": "", "lat": None, "lon": None}
            stop_name = str(stop.get("name") or "").strip()
            if not stop_name or stop_name.casefold() == "przystanek":
                stop_name = str(row.get("_name") or gtfs_stop_names.get(normalized_sid) or "Przystanek").strip()
            sequence_key = str(row.get("stopSequence", row.get("stop_sequence", ""))).strip().replace(".0", "")
            time_value = scheduled_by_stop.get(str(sid).strip().replace(".0", "")) or scheduled_by_sequence.get(sequence_key)
            scheduled_time = None
            estimated_time = None
            if time_value:
                try:
                    raw_time = str(time_value).strip().replace("Z", "+00:00")
                    try:
                        parsed = datetime.fromisoformat(raw_time)
                    except ValueError:
                        clock_value = raw_time[:8]
                        try:
                            parsed = datetime.strptime(clock_value, "%H:%M:%S")
                        except ValueError:
                            parsed = datetime.strptime(raw_time[:5], "%H:%M")
                    scheduled_time = parsed.strftime("%H:%M")
                    if delay is not None:
                        adjusted = datetime(2000, 1, 1, parsed.hour, parsed.minute, parsed.second) + timedelta(seconds=delay)
                        estimated_time = adjusted.strftime("%H:%M")
                except (TypeError, ValueError):
                    pass
            result.append({
                "stopId": sid,
                "name": stop_name,
                "code": stop["code"],
                "sequence": row.get("stopSequence"),
                "lat": stop["lat"],
                "lon": stop["lon"],
                "isOnDemand": (demand_by_stop.get(str(sid).strip().replace(".0", ""), False) or demand_by_sequence.get(sequence_key, False) or stop.get("isOnDemand", False)),
                "scheduledTime": scheduled_time,
                "estimatedTime": estimated_time,
            })

        # Project the live GPS position onto each segment between consecutive
        # stops. The fractional part places the bus between the two stops.
        # Coordinates are converted to local metres for a stable short-segment projection.
        current_index = 0.0
        if lat is not None and lon is not None and result:
            earth_radius = 6371000.0
            reference_lat = math.radians(lat)
            gps_x, gps_y = 0.0, 0.0
            projected_stops = []
            for stop in result:
                if stop["lat"] is None or stop["lon"] is None:
                    projected_stops.append(None)
                    continue
                stop_lat = math.radians(float(stop["lat"]))
                stop_lon = math.radians(float(stop["lon"]))
                x = earth_radius * math.cos(reference_lat) * (stop_lon - math.radians(lon))
                y = earth_radius * (stop_lat - reference_lat)
                projected_stops.append((x, y))

            best_match = None
            # Find the nearest point on every consecutive stop-to-stop segment.
            for index in range(len(projected_stops) - 1):
                a_point, b_point = projected_stops[index], projected_stops[index + 1]
                if a_point is None or b_point is None:
                    continue
                ax, ay = a_point
                bx, by = b_point
                dx, dy = bx - ax, by - ay
                length_squared = dx * dx + dy * dy
                fraction = 0.0 if length_squared <= 0.01 else max(
                    0.0, min(1.0, (-(ax * dx + ay * dy)) / length_squared)
                )
                nearest_x = ax + fraction * dx
                nearest_y = ay + fraction * dy
                distance = math.hypot(nearest_x, nearest_y)
                if best_match is None or distance < best_match[0]:
                    best_match = (distance, index + fraction)

            # A single-stop trip (or missing segment coordinates) falls back to
            # the nearest stop, but never invents movement when GPS is far away.
            if best_match is not None and best_match[0] <= 1500:
                current_index = best_match[1]
            elif best_match is None:
                nearest = []
                for index, point in enumerate(projected_stops):
                    if point is not None:
                        nearest.append((math.hypot(point[0], point[1]), index))
                if nearest:
                    distance, nearest_index = min(nearest)
                    if distance <= 1500:
                        current_index = float(nearest_index)
        return {
            "routeId": route_id,
            "tripId": trip_id,
            "stops": result,
            "count": len(result),
            "currentIndex": current_index,
            "scheduleRows": schedule_row_count,
            "scheduleMatch": schedule_match,
            "timesFound": len(scheduled_by_stop),
            "diagnostics": schedule_diagnostics,
            "source": "ZTM stopsInTrip + stops + stopTimes",
        }
    except Exception as error:
        return JSONResponse(
            status_code=502,
            content={"stops": [], "count": 0, "error": "Nie udało się pobrać przystanków kursu: " + str(error)[:220]},
        )

@app.get("/api/vehicle-duty/{route_id}/{vehicle_service}")
async def get_vehicle_duty(route_id: str, vehicle_service: str, city: str = "gdansk", trip_id: str = ""):
    """Return all trips and passenger stop times for one vehicle duty/block."""
    if city == "gdynia":
        try:
            service = str(vehicle_service or "").strip()
            block_id = service[len("GDYNIA-"):] if service.startswith("GDYNIA-") else ""
            # The live card may send the raw GTFS block (for example "26-09")
            # without the GDYNIA- prefix. Resolve it against trips.txt before
            # trying CristalBUS, otherwise a valid GTFS block is mistaken for
            # an operator brigade and the vehicle duty panel stays empty.
            if service and not block_id:
                feed_for_block = await _gdynia_feed()
                matching_blocks = {
                    str(row.get("block_id") or "").strip()
                    for row in feed_for_block.get("trips", {}).values()
                    if str(row.get("block_id") or "").strip()
                }
                if service in matching_blocks:
                    block_id = service
                else:
                    normalized_service = service.casefold()
                    block_id = next((candidate for candidate in matching_blocks
                                     if candidate.casefold() == normalized_service), "")
            # Prefer CristalBUS only when the identifier is not a known GTFS block.
            if service and not block_id and not service.startswith("GDYNIA-"):
                cristal = await _cristalbus_duty_schedule(service)
                if cristal.get("courses"):
                    # Enrich CristalBUS stop names with official GTFS coordinates
                    # so every course can calculate distance and draw on the map.
                    feed = await _gdynia_feed()
                    stop_index = {}
                    for feed_stop in feed.get("stops", []):
                        stop_name = " ".join(str(feed_stop.get("stop_name") or "").casefold().split())
                        if stop_name:
                            stop_index.setdefault(stop_name, feed_stop)
                    for course in cristal.get("courses", []):
                        for duty_stop in course.get("stops", []):
                            stop_name = " ".join(str(duty_stop.get("name") or "").casefold().split())
                            match_stop = stop_index.get(stop_name)
                            if match_stop:
                                duty_stop["lat"] = match_stop.get("stop_lat", match_stop.get("lat"))
                                duty_stop["lon"] = match_stop.get("stop_lon", match_stop.get("lon"))
                    return cristal
            if not block_id and trip_id:
                feed = await _gdynia_feed()
                live_id = str(trip_id).strip()
                trip = feed["trips"].get(live_id)
                if not trip:
                    match = next((row for key, row in feed["trips"].items()
                                  if str(key).endswith(live_id) or live_id.endswith(str(key))), None)
                    trip = match
                block_id = str((trip or {}).get("block_id") or "").strip()
            if not block_id and trip_id:
                # Resolve unmatched realtime trip IDs by route and current timetable.
                feed = await _gdynia_feed()
                now = datetime.now(ZoneInfo("Europe/Warsaw"))
                now_minutes = now.hour * 60 + now.minute
                candidates = {tid: row for tid, row in feed["trips"].items()
                              if route_id and str(row.get("route_id") or "") == str(route_id)}
                grouped = {}
                for row in _gdynia_iter_table("stop_times.txt"):
                    tid = str(row.get("trip_id", ""))
                    if tid in candidates:
                        grouped.setdefault(tid, []).append(row)
                def distance(item):
                    tid, rows = item
                    rows.sort(key=lambda x: int(x.get("stop_sequence") or 0))
                    def to_min(row, keys):
                        value = next((row.get(key) for key in keys if row.get(key)), "")
                        try:
                            hh, mm = map(int, str(value).split(":")[:2])
                            return hh * 60 + mm
                        except Exception:
                            return 10**9
                    first = to_min(rows[0], ("departure_time", "arrival_time")) if rows else 10**9
                    last = to_min(rows[-1], ("arrival_time", "departure_time")) if rows else 10**9
                    return (0 if first <= now_minutes <= last else min(abs(now_minutes-first), abs(now_minutes-last)), abs(now_minutes-first))
                selected = min(grouped.items(), key=distance, default=None)
                if selected:
                    block_id = str(candidates[selected[0]].get("block_id") or "").strip()
            if block_id:
                block_result = await _gdynia_block_schedule("GDYNIA-" + block_id)
                if block_result.get("courses"):
                    return block_result
                # Calendar exceptions can hide an assigned live block. Retry
                # with every trip assigned to that block, preserving GTFS stop times.
                feed = await _gdynia_feed()
                block_trips = {tid: row for tid, row in feed["trips"].items()
                               if str(row.get("block_id") or "").strip() == block_id}
                stop_names = {str(x.get("stop_id", "")): str(x.get("stop_name") or "Przystanek")
                              for x in feed["stops"]}
                grouped = {}
                for row in _gdynia_iter_table("stop_times.txt"):
                    tid = str(row.get("trip_id", ""))
                    if tid not in block_trips:
                        continue
                    sid = str(row.get("stop_id", ""))
                    grouped.setdefault(tid, []).append({
                        "stopId": sid, "name": stop_names.get(sid, "Przystanek"),
                        "time": _gdynia_clock(row.get("departure_time") or row.get("arrival_time")),
                        "sequence": int(row.get("stop_sequence") or 0), "note": "", "onDemand": False})
                courses = []
                for tid, rows in grouped.items():
                    rows.sort(key=lambda x: x["sequence"])
                    if rows:
                        trip = block_trips[tid]
                        times = [x["time"] for x in rows if x["time"]]
                        route_id_value = str(trip.get("route_id") or "")
                        route_name = next((str(x.get("route_short_name") or x.get("route_long_name") or route_id_value)
                                           for x in feed["routes"] if str(x.get("route_id")) == route_id_value), route_id_value)
                        courses.append({"tripId": tid, "routeId": route_id_value,
                            "routeShortName": route_name, "service": "GDYNIA-" + block_id,
                            "startTime": times[0] if times else "", "endTime": times[-1] if times else "",
                            "direction": str(trip.get("trip_headsign") or ""), "stops": rows})
                courses.sort(key=lambda x: (x["startTime"] or "99:99", str(x["routeShortName"])))
                if courses:
                    return {"date": datetime.now(ZoneInfo("Europe/Warsaw")).strftime("%Y-%m-%d"),
                            "vehicleService": "GDYNIA-" + block_id, "blockId": block_id,
                            "courses": courses, "count": len(courses),
                            "source": "ZDiZ Gdynia GTFS · block_id"}
            # Last fallback: public CristalBUS operator duty, if an actual service
            # identifier (not a synthetic GTFS block) was supplied.
            if service and not service.startswith("GDYNIA-"):
                cristal = await _cristalbus_duty_schedule(service)
                if cristal.get("courses"):
                    return cristal
            return {"date": datetime.now(ZoneInfo("Europe/Warsaw")).strftime("%Y-%m-%d"),
                    "vehicleService": service, "courses": [], "count": 0,
                    "source": "ZDiZ Gdynia GTFS / CristalBUS",
                    "error": "Nie znaleziono kursów dla bloku pojazdu w GTFS Gdyni."}
        except Exception as error:
            print("[GDYNIA DUTY] " + repr(error))
            return JSONResponse(status_code=502, content={"courses": [],
                "error": "Nie udało się pobrać rozkładu brygady Gdyni: " + str(error)[:200]})
    global _stops_cache, _stops_loaded_at, _stop_times_cache
    try:
        today = datetime.now(ZoneInfo("Europe/Warsaw")).strftime("%Y-%m-%d")
        response_key = today + ":" + str(route_id) + ":" + str(vehicle_service) + ":" + str(trip_id or "")
        response_cached = _vehicle_duty_response_cache.get(response_key)
        if response_cached and time.time() - response_cached.get("loaded_at", 0) < 1800:
            return {**response_cached["data"], "cached": True}
        cache_key = today + ":" + str(route_id)
        cached = _stop_times_cache.get(cache_key)
        async with httpx.AsyncClient(timeout=40, follow_redirects=True) as client:
            if not _stops_cache or time.time() - _stops_loaded_at > 86400:
                stop_response = await client.get(STOPS_URL)
                stop_response.raise_for_status()
                raw_stops = stop_response.json()
                stop_records = raw_stops if isinstance(raw_stops, list) else []
                if isinstance(raw_stops, dict):
                    stop_records = raw_stops.get("stops") or raw_stops.get("results") or raw_stops.get("data") or []
                    if not stop_records:
                        dated = [(key, value.get("stops")) for key, value in raw_stops.items()
                                 if isinstance(value, dict) and isinstance(value.get("stops"), list)]
                        if dated:
                            stop_records = sorted(dated, key=lambda item: item[0])[-1][1]
                _stops_cache = _trim_records_in_place(stop_records, _STOPS_FIELDS)
                _stops_loaded_at = time.time()
            if not cached or time.time() - cached.get("loaded_at", 0) > 1800:
                schedule_response = await client.get("https://ckan2.multimediagdansk.pl/stopTimes",
                                                     params={"date": today, "routeId": route_id})
                schedule_response.raise_for_status()
                raw_schedule = schedule_response.json()
                schedule_records = raw_schedule if isinstance(raw_schedule, list) else []
                if isinstance(raw_schedule, dict):
                    schedule_records = (raw_schedule.get("stopTimes") or raw_schedule.get("stop_times") or
                                        raw_schedule.get("results") or raw_schedule.get("data") or [])
                    if isinstance(schedule_records, dict):
                        schedule_records = (schedule_records.get("stopTimes") or
                                            schedule_records.get("stop_times") or
                                            schedule_records.get("results") or [])
                    if not schedule_records:
                        for value in raw_schedule.values():
                            if isinstance(value, dict):
                                schedule_records = (value.get("stopTimes") or value.get("stop_times") or
                                                    value.get("results") or [])
                                if schedule_records:
                                    break
                _store_stop_times_cache(cache_key, schedule_records)
                cached = _stop_times_cache[cache_key]
        def norm(value):
            return str(value).strip().replace(".0", "") if value is not None else ""
        wanted_service = norm(vehicle_service)
        route_rows = [row for row in cached.get("records", []) if isinstance(row, dict)]
        duty_rows = [row for row in route_rows
                     if norm(row.get("busServiceName") or row.get("bus_service_name") or
                             row.get("vehicleService") or row.get("vehicle_service")) == wanted_service]
        # GPS may identify the active trip correctly while its vehicleService
        # differs from the value used by the static stopTimes feed. In that case,
        # resolve the trip first and use its service assignment; if that is absent,
        # still show the active trip instead of an empty vehicle card.
        if not duty_rows and trip_id:
            wanted_trip = norm(trip_id)
            trip_rows = [row for row in route_rows
                         if norm(row.get("tripId") or row.get("trip_id")) == wanted_trip]
            if trip_rows:
                matched_service = next((norm(row.get("busServiceName") or row.get("bus_service_name") or
                                             row.get("vehicleService") or row.get("vehicle_service"))
                                        for row in trip_rows
                                        if norm(row.get("busServiceName") or row.get("bus_service_name") or
                                                row.get("vehicleService") or row.get("vehicle_service"))), "")
                if matched_service:
                    duty_rows = [row for row in route_rows
                                 if norm(row.get("busServiceName") or row.get("bus_service_name") or
                                         row.get("vehicleService") or row.get("vehicle_service")) == matched_service]
                if not duty_rows:
                    duty_rows = trip_rows
        if not duty_rows:
            return {"date": today, "vehicleService": vehicle_service, "courses": [],
                    "count": 0, "source": "ZTM stopTimes",
                    "error": "Nie znaleziono brygady ani kursu GPS w rozkładzie ZTM dla tej linii."}
        stop_lookup = {}
        for item in _stops_cache:
            if not isinstance(item, dict):
                continue
            sid = item.get("stopId", item.get("stop_id", item.get("id")))
            if sid is None:
                continue
            demand_fields = (
                "onDemand", "isOnDemand", "requestStop", "request_stop",
                "stopOnRequest", "stop_on_request", "stopType", "stop_type",
                "noteSymbol", "noteDescription",
            )
            demand_values = [item.get(field) for field in demand_fields if item.get(field) is not None]
            demand_text = " ".join(str(value).strip().lower() for value in demand_values)
            is_on_demand = any(
                value is True or str(value).strip().lower() in ("1", "true", "yes", "tak")
                for value in demand_values
            ) or any(marker in demand_text for marker in (
                "n/ż", "n/z", "na żądanie", "na zadanie", "on demand", "on-demand"
            ))
            stop_lookup[norm(sid)] = {
                "name": item.get("stopName") or item.get("stopDesc") or
                        item.get("stop_name") or item.get("name") or "Przystanek",
                "code": item.get("subName") or item.get("stopCode") or "",
                "lat": item.get("stopLat", item.get("stop_lat", item.get("lat", item.get("latitude")))),
                "lon": item.get("stopLon", item.get("stop_lon", item.get("lon", item.get("longitude")))),
                "isOnDemand": is_on_demand,
            }
        grouped = {}
        for row in duty_rows:
            order = norm(row.get("order")) or norm(row.get("tripId") or row.get("trip_id"))
            grouped.setdefault(order, []).append(row)
        courses = []
        for order, rows in grouped.items():
            rows.sort(key=lambda item: int(item.get("stopSequence") or item.get("stop_sequence") or 0))
            passenger_stops = []
            for item in rows:
                if item.get("passenger") is False or str(item.get("nonpassenger", "0")) == "1":
                    continue
                sid = norm(item.get("stopId") or item.get("stop_id"))
                info = stop_lookup.get(sid, {})
                raw_time = (item.get("departureTime") or item.get("departure_time") or
                            item.get("arrivalTime") or item.get("arrival_time"))
                try:
                    parsed = datetime.fromisoformat(str(raw_time).replace("Z", "+00:00"))
                    clock = parsed.strftime("%H:%M")
                except (TypeError, ValueError):
                    clock = str(raw_time)[11:16] if raw_time and len(str(raw_time)) >= 16 else "—"
                passenger_stops.append({
                    "stopId": sid,
                    "name": info.get("name") or "Przystanek",
                    "code": info.get("code") or "",
                    "sequence": item.get("stopSequence") or item.get("stop_sequence"),
                    "time": clock,
                    "lat": info.get("lat"),
                    "lon": info.get("lon"),
                    "isOnDemand": (_is_on_demand_stop(item) or info.get("isOnDemand", False)),
                })
            if passenger_stops:
                courses.append({
                    "order": order,
                    "tripId": rows[0].get("tripId") or rows[0].get("trip_id"),
                    "startTime": passenger_stops[0]["time"],
                    "endTime": passenger_stops[-1]["time"],
                    "headsign": passenger_stops[-1]["name"],
                    "stops": passenger_stops,
                })
        def sort_course(course):
            try:
                order_value = int(course.get("order") or 0)
            except (TypeError, ValueError):
                order_value = 0
            return (course.get("startTime") or "99:99", order_value)
        courses.sort(key=sort_course)
        result = {"date": today, "vehicleService": vehicle_service, "courses": courses,
                  "count": len(courses), "source": "ZTM stopTimes + stops"}
        _vehicle_duty_response_cache[response_key] = {"loaded_at": time.time(), "data": result}
        if len(_vehicle_duty_response_cache) > 120:
            oldest = sorted(_vehicle_duty_response_cache,
                            key=lambda key: _vehicle_duty_response_cache[key].get("loaded_at", 0))[:-120]
            for old_key in oldest:
                _vehicle_duty_response_cache.pop(old_key, None)
        return result
    except Exception as error:
        return JSONResponse(status_code=502, content={
            "courses": [],
            "error": "Nie udało się pobrać rozkładu brygady ZTM: " + str(error)[:220],
        })



async def _gdansk_gtfs_table(filename):
    """Read one official Gdansk GTFS table from a shared ZIP cache."""
    global _gtfs_feed_bytes, _gtfs_feed_loaded_at
    if not _gtfs_feed_bytes or time.time() - _gtfs_feed_loaded_at > 21600:
        async with _gtfs_feed_lock:
            if not _gtfs_feed_bytes or time.time() - _gtfs_feed_loaded_at > 21600:
                async with httpx.AsyncClient(
                    timeout=httpx.Timeout(45.0, connect=12.0),
                    follow_redirects=True,
                    headers={"User-Agent": "Transportie/1.0", "Accept": "application/zip"},
                ) as client:
                    response = await client.get(
                        "https://ckan.multimediagdansk.pl/dataset/c24aa637-3619-4dc2-a171-a23eec8f2172/resource/30e783e4-2bec-4a7d-bb22-ee3e3b26ca96/download/gtfsgoogle.zip"
                    )
                    response.raise_for_status()
                    if not response.content.startswith(b"PK"):
                        raise ValueError("ZTM nie zwrócił prawidłowego pliku GTFS.")
                    _gtfs_feed_bytes = response.content
                    _gtfs_feed_loaded_at = time.time()
    with zipfile.ZipFile(io.BytesIO(_gtfs_feed_bytes)) as zf:
        actual = next((name for name in zf.namelist()
                       if name == filename or name.endswith("/" + filename)), None)
        if not actual:
            raise ValueError("W pliku GTFS brakuje tabeli " + filename)
        with zf.open(actual) as raw:
            return list(csv.DictReader(io.TextIOWrapper(raw, encoding="utf-8-sig", newline="")))


async def _gdansk_gtfs_routes():
    rows = await _gdansk_gtfs_table("routes.txt")
    routes = []
    for row in rows:
        route_id = str(row.get("route_id") or "").strip()
        short_name = str(row.get("route_short_name") or row.get("route_long_name") or "").strip()
        if route_id and short_name:
            routes.append({"routeId": route_id, "routeShortName": short_name,
                           "routeLongName": str(row.get("route_long_name") or "")})
    routes.sort(key=lambda item: (not item["routeShortName"].isdigit(),
                                  item["routeShortName"].casefold()))
    if not routes:
        raise ValueError("Plik GTFS nie zawiera rozpoznawalnych linii.")
    return routes


async def _gdansk_gtfs_line_schedule(route_id, date=""):
    """Build line courses from official GTFS if CKAN stopTimes is unavailable."""
    try:
        service_date = datetime.strptime(date, "%Y-%m-%d").date() if date else datetime.now(ZoneInfo("Europe/Warsaw")).date()
    except ValueError:
        raise ValueError("Nieprawidłowa data rozkładu.")
    today_gtfs = service_date.strftime("%Y%m%d")
    weekday = ("monday", "tuesday", "wednesday", "thursday",
               "friday", "saturday", "sunday")[service_date.weekday()]
    stops, trips, calendar, exceptions = await asyncio.gather(
        _gdansk_gtfs_table("stops.txt"),
        _gdansk_gtfs_table("trips.txt"),
        _gdansk_gtfs_table("calendar.txt"),
        _gdansk_gtfs_table("calendar_dates.txt"),
    )
    stop_names = {str(row.get("stop_id") or ""): str(row.get("stop_name") or "Przystanek") for row in stops}
    active_services = set()
    has_calendar = bool(calendar or exceptions)
    for row in calendar:
        if (str(row.get("start_date") or "") <= today_gtfs <= str(row.get("end_date") or "")
                and str(row.get(weekday) or "") == "1"):
            active_services.add(str(row.get("service_id") or ""))
    for row in exceptions:
        if str(row.get("date") or "") == today_gtfs:
            sid = str(row.get("service_id") or "")
            if str(row.get("exception_type") or "") == "1":
                active_services.add(sid)
            elif str(row.get("exception_type") or "") == "2":
                active_services.discard(sid)
    wanted_trips = {}
    for trip in trips:
        if str(trip.get("route_id") or "") != str(route_id):
            continue
        service_id = str(trip.get("service_id") or "")
        if has_calendar and service_id not in active_services:
            continue
        trip_id = str(trip.get("trip_id") or "")
        if trip_id:
            wanted_trips[trip_id] = trip
    grouped = {}
    # Stream the large stop_times table instead of materializing it in RAM.
    with zipfile.ZipFile(io.BytesIO(_gtfs_feed_bytes)) as zf:
        actual = next((name for name in zf.namelist()
                       if name == "stop_times.txt" or name.endswith("/stop_times.txt")), None)
        if not actual:
            raise ValueError("W pliku GTFS brakuje tabeli stop_times.txt")
        with zf.open(actual) as raw:
            for row in csv.DictReader(io.TextIOWrapper(raw, encoding="utf-8-sig", newline="")):
                trip_id = str(row.get("trip_id") or "")
                if trip_id not in wanted_trips:
                    continue
                clock = str(row.get("departure_time") or row.get("arrival_time") or "").strip()
                if not clock:
                    continue
                try:
                    sequence = int(float(row.get("stop_sequence") or 0))
                except (TypeError, ValueError):
                    sequence = 0
                sid = str(row.get("stop_id") or "")
                grouped.setdefault(trip_id, []).append({
                    "stopId": sid, "name": stop_names.get(sid, "Przystanek"),
                    "time": clock[:5], "sequence": sequence, "note": "", "onDemand": False,
                })
    courses = []
    for trip_id, course_stops in grouped.items():
        course_stops.sort(key=lambda item: item["sequence"])
        trip = wanted_trips[trip_id]
        passenger_stops = [
            stop for stop in course_stops
            if not re.search(r"\bzajezdnia\b|\bbaza postojowa\b|\bpętla techniczna\b",
                             str(stop["name"]).casefold())
        ]
        if passenger_stops:
            courses.append({
                "tripId": trip_id, "service": "", "order": "",
                "direction": str(trip.get("trip_headsign") or passenger_stops[-1]["name"]),
                "start": next((stop["time"] for stop in passenger_stops if stop["time"]), ""),
                "stops": passenger_stops,
            })
    courses.sort(key=lambda item: (item["start"] or "99:99", item["direction"]))
    return {"date": service_date.isoformat(), "courses": courses, "count": len(courses),
            "source": "ZTM GTFS (awaryjne źródło)"}

@app.get("/api/routes")
async def get_routes(city: str = "gdansk"):
    """Return the current passenger line list for the selected city."""
    if city == "gdynia":
        try:
            feed = await _gdynia_feed()
            routes = [{"routeId": str(item.get("route_id") or ""),
                       "routeShortName": str(item.get("route_short_name") or item.get("route_long_name") or item.get("route_id") or ""),
                       "routeLongName": str(item.get("route_long_name") or "")}
                      for item in feed["routes"] if item.get("route_id")]
            routes.sort(key=lambda item: (not item["routeShortName"].isdigit(), item["routeShortName"]))
            return {"routes": routes, "count": len(routes), "cached": time.time() - feed["loaded_at"] > 0,
                    "source": "ZDiZ Gdynia GTFS"}
        except Exception as error:
            return JSONResponse(status_code=502, content={"routes": [], "error": "Nie udało się pobrać linii Gdyni: " + str(error)[:200]})
    global _routes_cache, _routes_loaded_at
    if _routes_cache is not None and time.time() - _routes_loaded_at < 3600:
        return {"routes": _routes_cache, "cached": True}
    try:
        async with httpx.AsyncClient(timeout=25, follow_redirects=True) as client:
            response = await client.get("https://ckan.multimediagdansk.pl/dataset/c24aa637-3619-4dc2-a171-a23eec8f2172/resource/22313c56-5acf-41c7-a5fd-dc5dc72b3851/download/routes.json")
            response.raise_for_status()
            raw = response.json()
        records = raw if isinstance(raw, list) else []
        if isinstance(raw, dict):
            dated = [(key, value.get("routes")) for key, value in raw.items()
                     if isinstance(value, dict) and isinstance(value.get("routes"), list)]
            if dated:
                records = sorted(dated, key=lambda item: item[0])[-1][1]
            else:
                records = raw.get("routes") or raw.get("results") or []
        routes = [item for item in records if isinstance(item, dict)
                  and item.get("routeId") is not None
                  and str(item.get("routeShortName") or "").strip()]
        # A successful HTTP 200 with an empty/unexpected JSON payload must also
        # trigger GTFS fallback; otherwise the timetable screen silently stays blank.
        if not routes:
            routes = await _gdansk_gtfs_routes()
        routes.sort(key=lambda item: (not str(item.get("routeShortName") or "").isdigit(),
                                      str(item.get("routeShortName") or "")))
        _routes_cache = routes
        _routes_loaded_at = time.time()
        return {"routes": routes, "cached": False}
    except Exception as error:
        if _routes_cache is not None:
            return {"routes": _routes_cache, "cached": True, "stale": True,
                    "warning": "Główne źródło linii jest niedostępne; używam zapisanej listy."}
        try:
            fallback_routes = await _gdansk_gtfs_routes()
            _routes_cache = fallback_routes
            _routes_loaded_at = time.time()
            return {"routes": fallback_routes, "count": len(fallback_routes),
                    "cached": False, "source": "ZTM GTFS (awaryjne źródło)"}
        except Exception as fallback_error:
            return JSONResponse(status_code=502, content={"routes": [],
                "error": "ZTM: " + str(error)[:120] + "; GTFS: " + str(fallback_error)[:140]})



@app.get("/api/announcements")
async def get_announcements(city: str = "gdansk"):
    """Return currently published service announcements for the selected city."""
    if city == "gdynia":
        return {"announcements": [], "count": 0, "source": "ZKM Gdynia", "note": "Komunikaty Gdyni nie są jeszcze podłączone."}
    global _announcements_cache, _announcements_loaded_at
    if _announcements_cache is not None and time.time() - _announcements_loaded_at < 120:
        return {**_announcements_cache, "cached": True}
    try:
        async with httpx.AsyncClient(timeout=httpx.Timeout(20.0, connect=8.0), follow_redirects=True) as client:
            response = await client.get(ANNOUNCEMENTS_URL, headers={"Accept": "application/json", "User-Agent": "Transportie-ZTM/1.0"})
            response.raise_for_status()
            raw = response.json()
        metadata = raw.get("metadata", {}) if isinstance(raw, dict) else {}
        rows = raw.get("results", []) if isinstance(raw, dict) else []
        if isinstance(rows, dict):
            rows = rows.get("results") or rows.get("announcements") or rows.get("komunikaty") or []
        if not isinstance(rows, list):
            rows = []
        now = datetime.now(ZoneInfo("Europe/Warsaw"))
        announcements = []
        for item in rows:
            if not isinstance(item, dict):
                continue
            start = item.get("publishFrom") or item.get("data_rozpoczecia")
            end = item.get("publishTo") or item.get("data_zakonczenia")
            def parse_publish(value):
                if not value:
                    return None
                try:
                    parsed = datetime.fromisoformat(str(value).replace("Z", "+00:00"))
                    if parsed.tzinfo is None:
                        parsed = parsed.replace(tzinfo=ZoneInfo("Europe/Warsaw"))
                    return parsed.astimezone(ZoneInfo("Europe/Warsaw"))
                except (TypeError, ValueError):
                    return None
            start_dt, end_dt = parse_publish(start), parse_publish(end)
            if start_dt and now < start_dt:
                continue
            if end_dt and now > end_dt:
                continue
            def plain_text(value):
                value = __import__("re").sub(r"(?is)<(script|style)[^>]*>.*?</\1>", " ", str(value or ""))
                value = __import__("re").sub(r"(?i)<br\s*/?>|</p>|</li>|</div>", "\n", value)
                value = __import__("re").sub(r"<[^>]+>", " ", value)
                value = __import__("html").unescape(value)
                return __import__("re").sub(r"[ \t]+", " ", value).strip()
            line_numbers = item.get("lineNumbers") or item.get("line_numbers") or []
            if isinstance(line_numbers, str):
                line_numbers = [part.strip() for part in line_numbers.split(",") if part.strip()]
            announcements.append({
                "title": plain_text(item.get("title") or item.get("tytul") or "Komunikat ZTM"),
                "summary": plain_text(item.get("summary") or ""),
                "content": plain_text(item.get("content") or item.get("tresc") or ""),
                "lineNumbers": line_numbers if isinstance(line_numbers, list) else [],
                "url": str(item.get("url") or "").strip(),
                "publishFrom": str(start or ""),
                "publishTo": str(end or ""),
            })
        announcements.sort(key=lambda item: item.get("publishFrom") or "", reverse=True)
        result = {"generationDate": metadata.get("generationDate") or raw.get("data_wygenerowania") or "",
                  "count": len(announcements), "announcements": announcements,
                  "source": "ZTM Gdańsk — bsk.json?v=2"}
        _announcements_cache = result
        _announcements_loaded_at = time.time()
        return {**result, "cached": False}
    except Exception as error:
        if _announcements_cache is not None:
            return {**_announcements_cache, "cached": True, "stale": True}
        return JSONResponse(status_code=502, content={"announcements": [], "count": 0,
            "error": "Nie udało się pobrać komunikatów ZTM: " + str(error)[:200]})


@app.get("/api/stop-schedule/{stop_id}")
async def get_stop_schedule(stop_id: str, city: str = "gdansk"):
    """Build the stop timetable from the selected city's official GTFS feed."""
    global _stop_schedule_cache, _gtfs_feed_bytes, _gtfs_feed_loaded_at
    if city == "gdynia":
        try:
            cache_key = "gdynia:" + datetime.now(ZoneInfo("Europe/Warsaw")).strftime("%Y-%m-%d") + ":" + str(stop_id)
            cached = _stop_schedule_cache.get(cache_key)
            if cached and time.time() - cached.get("loaded_at", 0) < 21600:
                return {**cached["data"], "cached": True}
            async with _gdynia_schedule_lock:
                cached = _stop_schedule_cache.get(cache_key)
                if cached and time.time() - cached.get("loaded_at", 0) < 21600:
                    return {**cached["data"], "cached": True}
                result = await _gdynia_stop_schedule(stop_id)
                _stop_schedule_cache[cache_key] = {"loaded_at": time.time(), "data": result}
                return result
        except Exception as error:
            return JSONResponse(status_code=502, content={"stopId": stop_id, "lines": [], "error": "Nie udało się pobrać rozkładu Gdyni: " + str(error)[:200]})
    today_dt = datetime.now(ZoneInfo("Europe/Warsaw"))
    today = today_dt.strftime("%Y-%m-%d")
    today_gtfs = today_dt.strftime("%Y%m%d")
    cache_key = today + ":" + str(stop_id)

    def norm_id(value):
        if value is None:
            return ""
        value = str(value).strip()
        return value[:-2] if value.endswith(".0") else value

    def csv_filename(zf, filename):
        return next((name for name in zf.namelist()
                     if name == filename or name.endswith("/" + filename)), None)

    def iter_csv(zf, filename):
        actual_name = csv_filename(zf, filename)
        if not actual_name:
            return
        with zf.open(actual_name) as raw:
            wrapper = io.TextIOWrapper(raw, encoding="utf-8-sig", newline="")
            yield from csv.DictReader(wrapper)

    cached = _stop_schedule_cache.get(cache_key)
    if cached and time.time() - cached.get("loaded_at", 0) < 21600:
        return {**cached["data"], "cached": True}

    try:
        # GTFS zawiera pełną listę linii, kursów i przystanków na kolejne dni.
        # Nie wyznaczamy już linii z stopsInTrip, bo ten zbiór potrafi pomijać
        # część wariantów i przez to usuwać całe linie z listy przystanku.
        if not _gtfs_feed_bytes or time.time() - _gtfs_feed_loaded_at > 21600:
            async with _gtfs_feed_lock:
                # Double-check after acquiring the lock: another request may
                # already have downloaded the daily GTFS feed.
                if not _gtfs_feed_bytes or time.time() - _gtfs_feed_loaded_at > 21600:
                    async with httpx.AsyncClient(timeout=httpx.Timeout(45.0, connect=12.0),
                                                 follow_redirects=True) as client:
                        feed_response = await client.get(
                            "https://ckan.multimediagdansk.pl/dataset/c24aa637-3619-4dc2-a171-a23eec8f2172/resource/30e783e4-2bec-4a7d-bb22-ee3e3b26ca96/download/gtfsgoogle.zip"
                        )
                        feed_response.raise_for_status()
                        if not feed_response.content.startswith(b"PK"):
                            raise ValueError("ZTM nie zwrócił prawidłowego pliku GTFS.")
                        _gtfs_feed_bytes = feed_response.content
                        _gtfs_feed_loaded_at = time.time()

        with zipfile.ZipFile(io.BytesIO(_gtfs_feed_bytes)) as zf:
            required = ("stop_times.txt", "trips.txt", "routes.txt")
            if any(not csv_filename(zf, name) for name in required):
                raise ValueError("W pliku GTFS brakuje wymaganych tabel.")

            wanted_stop = norm_id(stop_id)
            stop_rows = []
            wanted_trip_ids = set()
            for row in iter_csv(zf, "stop_times.txt"):
                if norm_id(row.get("stop_id")) != wanted_stop:
                    continue
                trip_id = norm_id(row.get("trip_id"))
                clock = (row.get("departure_time") or row.get("arrival_time") or "").strip()
                if trip_id and clock:
                    wanted_trip_ids.add(trip_id)
                    stop_rows.append((trip_id, clock, row.get("stop_sequence", "")))

            trips = {}
            for row in iter_csv(zf, "trips.txt"):
                trip_id = norm_id(row.get("trip_id"))
                if trip_id in wanted_trip_ids:
                    trips[trip_id] = {
                        "route_id": norm_id(row.get("route_id")),
                        "service_id": norm_id(row.get("service_id")),
                        "headsign": (row.get("trip_headsign") or "").strip(),
                    }

            # Uwzględnij wyjątki kalendarza (święta, dni specjalne) i zwykły kalendarz.
            active_services = set()
            has_calendar = False
            weekday = ("monday", "tuesday", "wednesday", "thursday",
                       "friday", "saturday", "sunday")[today_dt.weekday()]
            # Stream GTFS tables row-by-row. Materializing trips/calendar tables
            # as lists caused large temporary RAM spikes on the small Render worker.
            for row in iter_csv(zf, "calendar.txt"):
                has_calendar = True
                if (norm_id(row.get("start_date")) <= today_gtfs <= norm_id(row.get("end_date"))
                        and norm_id(row.get(weekday)) == "1"):
                    active_services.add(norm_id(row.get("service_id")))

            # Apply exceptions after the regular calendar (type 2 removes service).
            for row in iter_csv(zf, "calendar_dates.txt"):
                has_calendar = True
                if norm_id(row.get("date")) == today_gtfs:
                    service_id = norm_id(row.get("service_id"))
                    if norm_id(row.get("exception_type")) == "1":
                        active_services.add(service_id)
                    elif norm_id(row.get("exception_type")) == "2":
                        active_services.discard(service_id)

            route_names = {}
            for row in iter_csv(zf, "routes.txt"):
                route_id = norm_id(row.get("route_id"))
                if route_id:
                    route_names[route_id] = (row.get("route_short_name") or
                                              row.get("route_long_name") or route_id).strip()

        grouped = {}
        for trip_id, clock, sequence in stop_rows:
            trip = trips.get(trip_id)
            if not trip or not trip["route_id"]:
                continue
            if has_calendar and trip["service_id"] not in active_services:
                continue
            route_id = trip["route_id"]
            grouped.setdefault(route_id, []).append({
                "time": clock[:5] if len(clock) >= 5 else clock,
                "direction": trip["headsign"] or "Kierunek nieznany",
                "service": "",
                "_sequence": norm_id(sequence),
            })

        result_lines = []
        for route_id, departures in grouped.items():
            departures.sort(key=lambda item: (item["time"], item["_sequence"]))
            for departure in departures:
                departure.pop("_sequence", None)
            result_lines.append({
                "routeId": route_id,
                "routeShortName": route_names.get(route_id, route_id),
                "departures": departures,
            })
        result_lines.sort(key=lambda item: (
            not str(item["routeShortName"]).isdigit(),
            str(item["routeShortName"])
        ))

        # Nazwę słupka pobierz z istniejącej listy przystanków, jeśli jest w cache.
        stop_name = ""
        for item in _stops_cache:
            if isinstance(item, dict) and norm_id(
                item.get("stopId", item.get("stop_id", item.get("id")))
            ) == norm_id(stop_id):
                stop_name = (item.get("stopName") or item.get("stopDesc") or
                             item.get("stop_name") or "")
                break

        result = {
            "date": today,
            "stopId": stop_id,
            "stopName": stop_name,
            "lines": result_lines,
            "count": len(result_lines),
            "source": "ZTM official GTFS",
            "partial": False,
            "unavailableRoutes": [],
        }
        _stop_schedule_cache[cache_key] = {"loaded_at": time.time(), "data": result}
        # Keep only five stop timetables; each one can contain many departures.
        if len(_stop_schedule_cache) > 5:
            oldest_keys = sorted(_stop_schedule_cache, key=lambda key: _stop_schedule_cache[key].get("loaded_at", 0))[:-5]
            for old_key in oldest_keys:
                _stop_schedule_cache.pop(old_key, None)
        return result
    except Exception as error:
        return JSONResponse(status_code=502, content={
            "date": today, "stopId": stop_id, "lines": [], "count": 0,
            "error": "Nie udało się pobrać rozkładu GTFS: " + str(error)[:200]
        })

@app.get("/api/line-schedule/{route_id}")
async def get_line_schedule(route_id: str, date: str = "", city: str = "gdansk"):
    """Return today's timetable grouped into individual courses for one line."""
    global _stops_cache, _stops_loaded_at, _line_schedule_cache
    if city == "gdynia":
        try:
            cache_key = "gdynia:" + (date or datetime.now(ZoneInfo("Europe/Warsaw")).strftime("%Y-%m-%d")) + ":" + str(route_id)
            cached = _line_schedule_cache.get(cache_key)
            if cached and time.time() - cached.get("loaded_at", 0) < 21600:
                return {**cached["data"], "cached": True}
            async with _gdynia_schedule_lock:
                cached = _line_schedule_cache.get(cache_key)
                if cached and time.time() - cached.get("loaded_at", 0) < 21600:
                    return {**cached["data"], "cached": True}
                result = await _gdynia_line_schedule(route_id, date)
                _line_schedule_cache[cache_key] = {"loaded_at": time.time(), "data": result}
                return result
        except Exception as error:
            return JSONResponse(status_code=502, content={"courses": [], "error": "Nie udało się pobrać rozkładu linii Gdyni: " + str(error)[:200]})
    try:
        today = datetime.now(ZoneInfo("Europe/Warsaw")).strftime("%Y-%m-%d")
        if date:
            try:
                today = datetime.strptime(date, "%Y-%m-%d").strftime("%Y-%m-%d")
            except ValueError:
                return JSONResponse(status_code=400, content={"error": "Nieprawidłowa data rozkładu."})
        cache_key = today + ":" + str(route_id)
        cached = _line_schedule_cache.get(cache_key)
        if cached and time.time() - cached.get("loaded_at", 0) < 1800:
            return {**cached["data"], "cached": True}
        async with httpx.AsyncClient(timeout=httpx.Timeout(18.0, connect=5.0), follow_redirects=True) as client:
            # Reuse the same compact route cache as the vehicle card.
            shared_key = today + ":" + str(route_id)
            shared = _stop_times_cache.get(shared_key)
            need_stops = not _stops_cache or time.time() - _stops_loaded_at > 86400
            async def fetch_schedule_rows():
                if shared and time.time() - shared.get("loaded_at", 0) < 1800:
                    return shared.get("records", [])
                schedule_response = await client.get(
                    "https://ckan2.multimediagdansk.pl/stopTimes",
                    params={"date": today, "routeId": route_id})
                schedule_response.raise_for_status()
                raw_schedule = schedule_response.json()
                found = raw_schedule if isinstance(raw_schedule, list) else []
                if isinstance(raw_schedule, dict):
                    found = raw_schedule.get("stopTimes") or raw_schedule.get("stop_times") or raw_schedule.get("results") or raw_schedule.get("data") or []
                    if not found:
                        for value in raw_schedule.values():
                            if isinstance(value, dict):
                                found = value.get("stopTimes") or value.get("stop_times") or value.get("results") or []
                                if found:
                                    break
                _store_stop_times_cache(shared_key, found)
                return _stop_times_cache.get(shared_key, {}).get("records", [])
            async def fetch_stop_rows():
                stop_response = await client.get(STOPS_URL)
                stop_response.raise_for_status()
                raw_stops = stop_response.json()
                found = raw_stops if isinstance(raw_stops, list) else []
                if isinstance(raw_stops, dict):
                    found = raw_stops.get("stops") or raw_stops.get("results") or raw_stops.get("data") or []
                    if not found:
                        dated = [(key, value.get("stops")) for key, value in raw_stops.items()
                                 if isinstance(value, dict) and isinstance(value.get("stops"), list)]
                        if dated:
                            found = sorted(dated, key=lambda item: item[0])[-1][1]
                return _trim_records_in_place(found, _STOPS_FIELDS)
            tasks = [fetch_schedule_rows()]
            if need_stops:
                tasks.append(fetch_stop_rows())
            loaded = await asyncio.gather(*tasks)
            rows = loaded[0]
            if need_stops:
                _stops_cache = loaded[1]
                _stops_loaded_at = time.time()
            rows = [row for row in rows if isinstance(row, dict)
                    and str(row.get("routeId", row.get("route_id", route_id))) == str(route_id)]

        # If CKAN stopTimes is unavailable or empty, use the official GTFS ZIP.
        if not rows:
            fallback = await _gdansk_gtfs_line_schedule(route_id, today)
            if fallback.get("courses"):
                _line_schedule_cache[cache_key] = {"loaded_at": time.time(), "data": fallback}
                return fallback

        stop_lookup = {}
        for item in _stops_cache:
            if not isinstance(item, dict):
                continue
            sid = item.get("stopId", item.get("stop_id", item.get("id")))
            if sid is not None:
                sid_key = str(sid).strip()
                if sid_key.endswith(".0"):
                    sid_key = sid_key[:-2]
                stop_lookup[sid_key] = item.get("stopName") or item.get("stopDesc") or item.get("stop_name") or "Przystanek"
        grouped = {}
        for row in rows if isinstance(rows, list) else []:
            if not isinstance(row, dict):
                continue
            trip_key = str(row.get("tripId") or row.get("trip_id") or "").strip()
            service_key = str(row.get("busServiceName") or row.get("bus_service_name") or "")
            order_key = str(row.get("order") or "")
            # Some ZTM rows omit tripId. The service and course order identify
            # the fallback course without splitting every stop into a separate group.
            group_trip_key = trip_key or ("fallback:" + service_key + ":" + order_key)
            key = (group_trip_key, service_key, order_key)
            grouped.setdefault(key, []).append(row)
        courses = []
        for (trip_id, service, order), course_rows in grouped.items():
            def sequence_number(item):
                try:
                    return int(float(item.get("stopSequence") or item.get("stop_sequence") or 0))
                except (TypeError, ValueError):
                    return 0
            course_rows.sort(key=sequence_number)
            stops = []
            for row in course_rows:
                raw_sid = row.get("stopId", row.get("stop_id", ""))
                sid = str(raw_sid).strip()
                if sid.endswith(".0"):
                    sid = sid[:-2]
                stop_name = stop_lookup.get(sid, "Przystanek")
                # Technical/depot points are not passenger stops.
                normalized_stop_name = str(stop_name).strip().casefold()
                if re.search(r"\bzajezdnia\b|\bzajezd\.?\b|\bbaza postojowa\b|\bpętla techniczna\b|\bstanowisko techniczne\b",
                             normalized_stop_name):
                    continue
                passenger = row.get("passenger")
                if passenger is not None and str(passenger).strip().casefold() in ("0", "false", "no", "nie"):
                    continue
                departure = str(row.get("departureTime") or row.get("departure_time") or
                                row.get("arrivalTime") or row.get("arrival_time") or "")
                clock = departure[-8:-3] if "T" in departure else departure[:5]
                note = row.get("noteDescription") or row.get("noteSymbol") or ""
                on_demand = _is_on_demand_stop(row) or _is_on_demand_stop({"noteDescription": note})
                stops.append({"stopId": sid, "name": stop_name,
                              "time": clock, "sequence": sequence_number(row),
                              "note": note, "onDemand": on_demand})
            if not stops:
                continue
            courses.append({"tripId": trip_id, "service": service, "order": order,
                            "direction": stops[-1]["name"],
                            "start": next((stop["time"] for stop in stops if stop["time"]), ""),
                            "stops": stops})
        courses.sort(key=lambda item: (item["start"] or "99:99", item["service"], item["order"]))
        result = {"date": today, "courses": courses, "count": len(courses)}
        # Keep a small rolling cache so switching between recently viewed lines is instant.
        # Keep only two full line timetables in memory on the small Render worker.
        _line_schedule_cache[cache_key] = {"loaded_at": time.time(), "data": result}
        if len(_line_schedule_cache) > 12:
            oldest_keys = sorted(_line_schedule_cache, key=lambda key: _line_schedule_cache[key].get("loaded_at", 0))[:-12]
            for old_key in oldest_keys:
                _line_schedule_cache.pop(old_key, None)
        return result
    except Exception as error:
        try:
            fallback = await _gdansk_gtfs_line_schedule(route_id, date)
            if fallback.get("courses"):
                fallback_key = fallback.get("date", "") + ":" + str(route_id)
                _line_schedule_cache[fallback_key] = {"loaded_at": time.time(), "data": fallback}
                return fallback
            return JSONResponse(status_code=502, content={"courses": [],
                "error": "Brak kursów w źródle ZTM i w GTFS dla wybranego dnia."})
        except Exception as fallback_error:
            return JSONResponse(status_code=502, content={"courses": [],
                "error": "ZTM: " + str(error)[:100] + "; awaryjne GTFS: " + str(fallback_error)[:140]})


@app.get("/api/departures/{stop_id}")
async def get_departures(stop_id: str, city: str = "gdansk"):
    """Return departures for one stop pole in the selected city."""
    if city == "gdynia":
        try:
            cache_key = "gdynia:" + datetime.now(ZoneInfo("Europe/Warsaw")).strftime("%Y-%m-%d") + ":" + str(stop_id)
            cached = _stop_schedule_cache.get(cache_key)
            if cached and time.time() - cached.get("loaded_at", 0) < 21600:
                data = cached["data"]
            else:
                async with _gdynia_schedule_lock:
                    cached = _stop_schedule_cache.get(cache_key)
                    if cached and time.time() - cached.get("loaded_at", 0) < 21600:
                        data = cached["data"]
                    else:
                        data = await _gdynia_stop_schedule(stop_id)
                        _stop_schedule_cache[cache_key] = {"loaded_at": time.time(), "data": data}
            rows = []
            for line in data.get("lines", []):
                for departure in line.get("departures", []):
                    clock = departure.get("time", "")
                    rows.append({"routeShortName": line.get("routeShortName", "—"),
                                 "routeId": line.get("routeId"), "headsign": departure.get("direction", "Kierunek nieznany"),
                                 "estimatedTime": clock, "theoreticalTime": clock,
                                 "vehicleCode": None, "live": False})
            rows.sort(key=lambda item: str(item.get("estimatedTime") or ""))
            return {"departures": rows[:200], "count": len(rows), "lastUpdate": None,
                    "source": "ZDiZ Gdynia GTFS (rozkład statyczny)", "live": False}
        except Exception as error:
            return JSONResponse(status_code=502, content={"departures": [], "error": "Nie udało się pobrać odjazdów Gdyni: " + str(error)[:200]})
    if not stop_id or not stop_id.strip():
        return JSONResponse(status_code=400, content={"departures": [], "error": "Brak identyfikatora słupka przystankowego."})

    cache_key = stop_id.strip()
    cached = _departures_cache.get(cache_key)
    if cached and time.time() - cached["loaded_at"] < 15:
        return {**cached["data"], "cached": True}

    errors = []
    async with httpx.AsyncClient(timeout=httpx.Timeout(12.0, connect=5.0), follow_redirects=True) as client:
        # Prefer the current ZTM feed; fall back to the legacy delays feed.
        for endpoint in (DEPARTURES_URL, "https://ckan2.multimediagdansk.pl/delays"):
            try:
                response = await client.get(
                    endpoint,
                    params={"stopId": stop_id.strip()},
                    headers={"Accept": "application/json", "User-Agent": "Transportie-ZTM/1.0"},
                )
                response.raise_for_status()
                data = response.json()
                rows = []
                queue = [data]
                last_update = None
                queue_index = 0
                while queue_index < len(queue):
                    node = queue[queue_index]
                    queue_index += 1
                    if isinstance(node, list):
                        if node and all(isinstance(item, dict) for item in node) and any(
                            any(key in item for key in (
                                "routeId", "routeShortName", "route_short_name",
                                "estimatedTime", "estimated_time", "theoreticalTime",
                                "theoretical_time", "vehicleCode", "vehicle_code"
                            )) for item in node
                        ):
                            rows.extend(node)
                        else:
                            queue.extend(item for item in node if isinstance(item, (dict, list)))
                    elif isinstance(node, dict):
                        last_update = last_update or node.get("lastUpdate") or node.get("last_update")
                        found = False
                        for key in ("departures", "departure", "delay", "delays", "results", "data", "items"):
                            value = node.get(key)
                            if isinstance(value, (list, dict)):
                                queue.append(value)
                                found = True
                        if not found:
                            queue.extend(value for value in node.values() if isinstance(value, (dict, list)))

                normalized = []
                seen = set()
                for row in rows:
                    route = (row.get("routeShortName") or row.get("route_short_name") or
                             row.get("route") or row.get("routeId") or row.get("route_id") or "")
                    direction = (row.get("headsign") or row.get("direction") or
                                 row.get("destination") or row.get("tripHeadsign") or "")
                    vehicle = (row.get("vehicleCode") or row.get("vehicle_code") or
                               row.get("vehicleId") or row.get("vehicle_id") or
                               row.get("vehicleNumber") or row.get("vehicle_number") or
                               row.get("fleetNumber"))
                    estimated = (row.get("estimatedTime") or row.get("estimated_time") or
                                 row.get("estimatedDepartureTime") or row.get("estimated_departure_time") or
                                 row.get("expectedTime") or row.get("plannedDepartureTime") or
                                 row.get("planned_departure_time") or row.get("arrivalTime") or
                                 row.get("arrival_time") or row.get("departureTime") or
                                 row.get("departure_time") or row.get("time"))
                    theoretical = (row.get("theoreticalTime") or row.get("theoretical_time") or
                                   row.get("theoreticalDepartureTime") or row.get("theoretical_departure_time") or
                                   row.get("scheduledTime") or row.get("scheduled_time"))
                    identity = (str(route), str(direction), str(vehicle), str(estimated), str(theoretical))
                    if identity in seen:
                        continue
                    seen.add(identity)
                    normalized.append({
                        **row,
                        "routeShortName": str(route) if route != "" else "—",
                        "headsign": str(direction) if direction else "Kierunek nieznany",
                        "vehicleCode": str(vehicle) if vehicle not in (None, "") else None,
                        "estimatedTime": estimated,
                        "theoreticalTime": theoretical,
                        "delayInSeconds": row.get("delayInSeconds", row.get("delay_in_seconds")),
                    })
                if normalized:
                    normalized.sort(key=lambda item: str(item.get("estimatedTime") or item.get("theoreticalTime") or ""))
                    result = {"lastUpdate": last_update, "departures": normalized[:200], "count": len(normalized)}
                    _departures_cache[cache_key] = {"loaded_at": time.time(), "data": result}
                    if len(_departures_cache) > 250:
                        oldest = sorted(_departures_cache, key=lambda key: _departures_cache[key]["loaded_at"])[:50]
                        for old_key in oldest:
                            _departures_cache.pop(old_key, None)
                    return result
                errors.append(endpoint.rsplit("/", 1)[-1] + ": pusta lista odjazdów")
            except Exception as error:
                errors.append(endpoint.rsplit("/", 1)[-1] + ": " + str(error)[:140])
