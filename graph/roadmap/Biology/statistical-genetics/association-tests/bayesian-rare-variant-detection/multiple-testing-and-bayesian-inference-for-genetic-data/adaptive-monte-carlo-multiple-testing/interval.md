# Interval

The bounds of hypothesis `i` after batch `l`. With `s = sampleCount γ n l` entries revealed in
the order `σ i` and `k` positives among them, both endpoints equal the add-one p-value
`(1 + k) / (n + 1)` when `s = n`; otherwise the bounds are `(0, 1)` when `l = 0` and
`bounds i l k` when `l > 0`.
