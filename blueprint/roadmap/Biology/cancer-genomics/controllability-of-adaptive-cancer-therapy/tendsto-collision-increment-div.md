# Quasi-invariant limit of one transition

Let `φ` be differentiable with differentiable
`φ'` and `K`-Lipschitz `φ''`. Let `ν_ε` be a probability law of the noise `η` for every real
`ε`, and for every transition size `ε > 0` let `ν_ε` have `∫ |η|³ dν_ε < ∞`, mean `0` and
variance `∫ η² dν_ε = ε σ²`. Assume `(∫ |η|³ dν_ε) / ε → 0` and
`Φε(ε, x / x_L) / ε → Φ_δ(x / x_L)` as `ε → 0⁺`. Then
`⟨φ(x') - φ(x)⟩ / ε → Φ_δ(x / x_L) x φ'(x) + (σ² / 2) x² φ''(x)` as `ε → 0⁺`, where
`x' = x + Φε(ε, x / x_L) x + x η` (`collisionIncrement`, `fokkerPlanckGenerator`).

## Sources

- A. Medaglia et al., arXiv:2110.05814, Section 2.2, equation (9) and the limit that follows it.
