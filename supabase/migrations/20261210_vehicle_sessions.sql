-- Persistent daily history for the Transportie "Co Wyjechało" panel.
-- The backend accesses this table with the Supabase service-role key only.
create table if not exists public.transportie_vehicle_sessions (
    session_key text primary key,
    service_date date not null,
    vehicle_code text not null,
    line text not null,
    duty text not null default '',
    route_id text not null default '',
    vehicle_service text not null default '',
    carrier text not null default '',
    started_at text,
    started_from_ztm boolean not null default false,
    last_seen_at text,
    ended_at text,
    active boolean not null default false,
    updated_at timestamptz not null default now()
);

create index if not exists transportie_vehicle_sessions_service_date_idx
    on public.transportie_vehicle_sessions (service_date);
create index if not exists transportie_vehicle_sessions_carrier_date_idx
    on public.transportie_vehicle_sessions (service_date, carrier);

alter table public.transportie_vehicle_sessions enable row level security;
revoke all on table public.transportie_vehicle_sessions from anon, authenticated;
grant all on table public.transportie_vehicle_sessions to service_role;
