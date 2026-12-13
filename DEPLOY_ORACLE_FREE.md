# Transportie – przygotowanie do hostingu Oracle Cloud Always Free

Ta gałąź dodaje obraz Docker dla istniejącego serwera FastAPI. Nie zmienia aplikacji, bazy Supabase ani działającego wdrożenia Render.

## Ważne

- Nie wyłączaj Rendera, dopóki nowy serwer nie przejdzie testów.
- Nie wpisuj kluczy Supabase do repozytorium ani do obrazu Docker.
- Oracle Cloud wymaga własnego konta i weryfikacji płatniczej. Dostępność zasobów Always Free zależy od regionu i limitów konta; przed utworzeniem VM sprawdź, czy wybrana konfiguracja jest oznaczona jako Always Free.
- Nie ma gwarancji, że każdy region udostępni bezpłatną maszynę.

## 1. Utwórz VM

W Oracle Cloud utwórz instancję Compute z obrazem Ubuntu LTS. Wybierz wyłącznie kształt/zasoby wyraźnie oznaczone jako Always Free. Skonfiguruj dostęp SSH i regułę ingress TCP 80/443 (oraz tymczasowo 8000 wyłącznie do testów, jeśli będzie potrzebny).

## 2. Zainstaluj Docker na VM

Zainstaluj Docker Engine zgodnie z oficjalną instrukcją dla Ubuntu:
https://docs.docker.com/engine/install/ubuntu/

## 3. Pobierz kod i zbuduj obraz

Na VM:

```bash
git clone --branch migration/oracle-free-hosting https://github.com/malina2092-png/ztm-gdansk-tracker.git
cd ztm-gdansk-tracker
docker build -t transportie:oracle .
```

## 4. Dodaj zmienne środowiskowe

Utwórz plik poza repozytorium, np. `/opt/transportie/transportie.env`, z aktualnymi wartościami używanymi na Renderze:

```dotenv
SUPABASE_URL=...
SUPABASE_KEY=...
```

Jeżeli obecna konfiguracja korzysta z osobnych zmiennych, zachowaj je również:
`SUPABASE_SERVICE_ROLE_KEY` oraz `OWNER_USERNAME`.

Ogranicz dostęp do pliku:
```bash
sudo chmod 600 /opt/transportie/transportie.env
```

Nie wysyłaj tych wartości w czacie i nie commituj pliku do GitHub.

## 5. Uruchom kontener

```bash
docker run -d \
  --name transportie \
  --restart unless-stopped \
  --env-file /opt/transportie/transportie.env \
  -p 8000:8000 \
  transportie:oracle
```

Na tym etapie aplikacja nasłuchuje na porcie 8000. Przed wystawieniem publicznie należy skonfigurować HTTPS (np. Caddy lub Nginx z certyfikatem Let's Encrypt) i kierować ruch z portu 443 do 8000.

## 6. Testy przed przełączeniem domeny

Sprawdź:
- czy strona główna ładuje się poprawnie;
- czy endpointy GPS, przystanków, odjazdów i rozkładów zwracają dane;
- czy logowanie, konto i ulubione działają z istniejącym Supabase;
- czy aplikacja nie restartuje się i nie przekracza limitów pamięci;
- czy PWA i ikony działają przez HTTPS.

Dopiero po przejściu testów zmień rekordy DNS domeny Transportie.pl na nowy serwer. Zachowaj możliwość szybkiego powrotu do Rendera.

## Rollback

Jeżeli testy nie przejdą, pozostaw DNS wskazujący na Render. Nie usuwaj starej usługi ani jej zmiennych środowiskowych.
