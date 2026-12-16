# Buyer State

Per-buyer invariant for an active curve `r` with linear-odds parameter `lam`, monopoly price
`v`, and common support cap `u`: `r` is concave and continuous on `[0, 1]` with `r(0) = 0`, `1 <
v ≤ u`, `lam > 0`, `odds r p = p / lam` on `(0, v]`, `p / (1 + odds r p) < v / (1 + v / lam)`
for `p ∈ (v, u)`, `(valueLaw r).real (Iio p) < 1` for `p ∈ (0, u)`, `r (sellQuantile r v)`
maximizes `r` on `[0, 1]`, `1 ≤ rightSlope r w` for `w ∈ (0, sellQuantile r v)`, and `r x ≤ u *
x` for `x ∈ [0, 1]`.
