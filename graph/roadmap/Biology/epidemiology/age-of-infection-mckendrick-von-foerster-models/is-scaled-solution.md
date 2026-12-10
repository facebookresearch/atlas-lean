# Scaled logistic delay epidemic equation

`f` solves the scaled logistic delay epidemic
equation of Sauer (2025, eqs. (3.3)–(3.4)), `f'(t) = β̃ f(t) {1 - β* f(t) - γ* f(t - 1)}` with
`β̃ = β τ`, `β* = β / (β + γ)` and `γ* = γ / (β + γ)`, and with history `φ` on `[-1, 0]`: `f = φ` on
`[-1, 0]`, `f` is continuous on `[-1, ∞)`, and at every `t ≥ 0` the right derivative of `f` is
given by the equation. Time is measured in units of `τ` and `f` is the infected fraction divided
by `β / (β + γ)`, a scaling of `IsSolution` that `isScaledSolution_iff` proves; the intended
domain is `β, γ, τ > 0`.

## Sources

- N. Sauer, "Epidemics: towards understanding undulation and decay", Afrika Matematika 36 (2025), 100, doi:10.1007/s13370-025-01318-5 (arXiv:2206.03133).
