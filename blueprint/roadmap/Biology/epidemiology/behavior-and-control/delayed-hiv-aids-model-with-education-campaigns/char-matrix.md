# Delayed HIV/AIDS model: characteristic matrix at a state

For a state
`(s₀, s₁, s₂, z, i)` and `ζ ∈ ℂ`, the matrix `𝓜_u(ζ)` of the linearization of (1.2) at that
state, in the variable order `(S₀, S₁, S₂, Z, I)`, with `E = e^{-ζ u}`: its rows are
`(-(μ + β₀ i + γ z), 0, 0, -γ s₀, -β₀ s₀ E)`,
`(γ₁ z, -(μ + β₁ i), 0, γ₁ s₀, -β₁ s₁ E)`,
`(γ₂ z, 0, -(μ + β₂ i), γ₂ s₀, -β₂ s₂ E)`,
`(0, 0, 0, -η, q)` and
`(β₀ i, β₁ i, β₂ i, 0, (β₀ s₀ + β₁ s₁ + β₂ s₂) E - (μ + d))`.
The delayed entries carry the factor `E` because the linearized equations read `I` at `t - u`.

## Sources

- D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with education campaigns", arXiv:2101.05925v2 (2021), Section 3, the linearized system (3.1) and the matrix in (3.2).
