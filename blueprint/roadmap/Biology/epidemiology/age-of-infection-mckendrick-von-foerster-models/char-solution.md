# Explicit solution of the McKendrick–von Foerster equation

The formula along
characteristics for `∂ₜ u + ∂ₐ u = f` with initial age profile `u₀` and inflow `b` at age `0`:
`u₀(a - t) + ∫_0^t f(s, a - t + s) ds` for `t ≤ a`, and `b(t - a) + ∫_{t-a}^t f(s, a - t + s) ds`
for `a < t`. Every solution on `[0, T] × [0, ∞)` agrees with it there
(`IsSolution.eq_charSolution`), and it is a solution when `f` is interval integrable along the
characteristic segments (`isSolution_charSolution`).
