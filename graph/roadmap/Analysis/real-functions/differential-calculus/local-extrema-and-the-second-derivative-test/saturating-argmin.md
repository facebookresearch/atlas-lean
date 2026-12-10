# Three-regime minimizer

For real `a`, `b` and `M`: `0` if `b ≥ -a`; otherwise `M` if
`b ≤ -a (1 + M)²`; otherwise `-1 + √(-b / a)`. For `a > 0` and `M ≥ 0` it is the unique
minimizer of `u ↦ a u + b u / (1 + u)` on `[0, M]` (`Real.isMinOn_saturating_iff`).
