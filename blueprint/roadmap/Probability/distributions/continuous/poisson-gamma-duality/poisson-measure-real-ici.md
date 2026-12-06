# Poisson Measure real Ici

The upper tail of Mathlib's `poissonMeasure r` at `n`:
`P(K ≥ n) = 1 - ∑_{j < n} e^{-r} r^j / (j!)`. It is `1` at `n = 0` and `1 - F_{n-1}(r)` for
`n ≥ 1` (`poissonMeasure_real_Ici_succ`).
