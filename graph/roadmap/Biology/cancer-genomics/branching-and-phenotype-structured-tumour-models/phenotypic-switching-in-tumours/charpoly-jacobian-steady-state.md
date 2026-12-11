# Characteristic polynomial at the positive steady state

For constant doses `u, v ≥ 0`
with `b e^α - μ - β u - γ v > 0`, the characteristic polynomial of the Jacobian at the steady
state `(N̄₁, N̄₂, K̄) = Params.steadyState u v` is `X³ + a₂ X² + a₁ X + a₀` with `a₂ > 0`, `a₀ > 0`,
`a₀ < a₂ a₁` and
`a₀ = 2 d K̄ ^ (2 / 3) e^{2α/3} (λ₁ τ₁ R² + λ₂ τ₂) / (3 R)`, where `K̄ = Params.capacity u v`,
`α = Params.logRatio u` and `R = Params.ratio u`.

## Sources

- M. Bodzioch, P. Bajger, U. Foryś, J. Cancer Res. Clin. Oncol. 147 (2021), Appendix, proof of Proposition 4 (the polynomial `P(λ)`), with the corrected entries `∂Nᵢ'/∂K` of `Params.jacobian` (the stated `a₀` is derived).
