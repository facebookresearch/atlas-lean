# Lookup With Probe Order

Lookup with the query's probe order replaced by `order`, charging one unit per inspected
slot, including the stopping slot, with the canonical budget of `m` probes. The cost is the
prefix of probes holding other keys plus one, capped at `m`. Slot zero extends short lists;
this extension is never used on a permutation of all `m` slots.
