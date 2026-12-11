# Periodic Step

One transition with insertion period `R`, where the counter records successful insertions
since the last rebuild. A state whose counter is already at least `R` is rejected. A successful
insertion increments the counter and, on reaching `R`, rebuilds the table with `rebuild` and
resets the counter to `0`. Deleting a present key writes a tombstone and leaves the counter
unchanged. Rejected calls (inserting a live key, a full probe sequence, deleting an absent key)
have no next state.
