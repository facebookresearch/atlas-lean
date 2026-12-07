# Reciprocal Size

Recurrence for finite query sizes with independent retention probability `0 ≤ p ≤ 1`.
With `q = 1-p`, start at `H = 0` for size zero and update `H` to
`q H + (1-q^(n+1))/(n+1)` on adding a label to a query of size `n`. It evaluates the
unconditional mean reciprocal sketch size with an empty sketch contributing zero.
