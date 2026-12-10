# Two-path collision extraction

If two distinct starting values `x ≠ y` recompute along
paths `p` and `q` to the same value `r` (with `k` levels remaining from a tree of `n` leaves at
position `i`), then the lockstep walk `findCollisionAux` returns a collision: two distinct
inputs of `h` with equal outputs.
