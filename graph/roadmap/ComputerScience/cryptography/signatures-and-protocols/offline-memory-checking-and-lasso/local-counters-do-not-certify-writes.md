# Local counters cannot certify read/write order

There is a two-step trace at a single
address, initialized to zero, that passes the local check even though its first read reports a
nonzero value. This same trace fails the global check.
