# Linear delay equation with forcing

`ε` solves the linear delay equation
`ε'(t) + b ε(t) + c ε(t - 1) = v(t)` with forcing `v` and history `φ` on `[-1, 0]` (Sauer 2025,
eq. (5.3)): `ε = φ` on `[-1, 0]`, `ε` is continuous on `[-1, ∞)`, and at every `t ≥ 0` the right
derivative of `ε` is `v(t) - b ε(t) - c ε(t - 1)`. With `v = 0`, `b = β̃ β*` and `c = β̃ γ*` it is
the linearization (5.2) of the scaled equation (`IsScaledSolution`) at its equilibrium `1`: by
`IsScaledSolution.isLinearSolution_deviation`, the deviation `f - 1` of a solution `f` solves it
with `v(t) = -(f(t) - 1) [b (f(t) - 1) + c (f(t - 1) - 1)]`.

## Sources

- N. Sauer, "Epidemics: towards understanding undulation and decay", Afrika Matematika 36 (2025), 100, doi:10.1007/s13370-025-01318-5 (arXiv:2206.03133).
