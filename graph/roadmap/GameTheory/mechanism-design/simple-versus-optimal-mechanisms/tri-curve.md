# Tri Curve

The triangular revenue curve:
`triCurve v q x = if x ≤ q then v x else v q (1 - x) / (1 - q)`. For `0 ≤ q < 1` it is the
triangle with vertices `(0, 0)`, `(q, v q)`, `(1, 0)` on `[0, 1]`; for `q = 1` it is the line
`x ↦ v x` on `[0, 1]`, ending at `(1, v)`.
