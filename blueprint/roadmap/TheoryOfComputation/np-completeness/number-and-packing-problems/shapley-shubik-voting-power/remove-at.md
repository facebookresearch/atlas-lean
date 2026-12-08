# Timed removal of one position

Walk the list with a countdown from `k`: each visited
position is one counted counter test. For `k < w.length` it returns the entry at `k` and the list
with that entry removed, after `k + 1` counted steps (`removeAt_ret`, `removeAt_time`). For
`k ≥ w.length` nothing is removed: it walks the whole list and returns the junk value `(0, w)`
(`removeAt_of_length_le`).
