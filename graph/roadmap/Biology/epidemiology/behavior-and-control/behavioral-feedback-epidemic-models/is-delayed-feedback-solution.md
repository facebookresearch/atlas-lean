# Solution of the delayed feedback equation

`Ĩ` solves
`Ĩ'(t) = γ (R₀ / ρ(t) - 1) Ĩ(t)` with `ρ(t) = delayedRestriction σ λ_C (Ĩ(t - d))` and history
`φ` on `[-d, 0]`: `Ĩ = φ` on `[-d, 0]`, `Ĩ` is continuous on `[-d, ∞)`, and at every `t ≥ 0`
the right derivative of `Ĩ` is `γ (R₀ / delayedRestriction σ λ_C (Ĩ(t - d)) - 1) Ĩ(t)`.

## Sources

- F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV, Eq. (6), and Section IV-B, Theorem 1.
