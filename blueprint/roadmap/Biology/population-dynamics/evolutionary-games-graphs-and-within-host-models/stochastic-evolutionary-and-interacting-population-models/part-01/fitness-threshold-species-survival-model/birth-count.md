# Birth Count

The number `C_j(f)` of members born at step `j ≥ 1` with fitness at most `f`:
among the `(I_j)₊` newborns, those whose fitness mark `U j i` lies below `f`.
With `(I_j)₊ = 0` (no births at step `j`) the count is `0`. The source draws all
fitness marks from one `U[0,1]` stream; the per-step array `U` gives the same
joint law of the birth counts.
