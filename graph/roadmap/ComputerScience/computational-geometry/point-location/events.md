# Sweep events of a finite segment set

A point belongs to `events S` if there is a
bijection `e` from `Fin (Fintype.card ↥S)` to the elements of `S` for which the point belongs
to `segmentSweepEvents` of the indexed family `fun i => (e i).val`.

## Sources

- derived here from `segmentSweepEvents`.
