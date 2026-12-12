# Weak solution of the metastasis density equation

For initial data `ρ⁰ ∈ L¹(Ω)` and
primary emission `f` on `(0, ∞) × Γ`, a curve `ρ ∈ C([0, ∞); L¹(Ω))` such that for every
`T > 0` and every space-time test function `φ`,

`∫₀^T ∫_Ω ρ (∂_t φ + G · ∇φ) + ∫_Ω ρ⁰ φ(0) - ∫_Ω ρ(T) φ(T)`
  `  + ∫₀^T ∫_Γ (N(σ) ∫_Ω β ρ(t) + f(t, σ)) φ(t, σ) dσ dt = 0`,

the identity that the divergence theorem gives for a smooth solution of
`∂_t ρ + div (G ρ) = 0`, `-G · ν ρ = N ∫_Ω β ρ + f` on `Γ`, `ρ(0) = ρ⁰`
(Definition 2.1 of the source).

## Sources

- S. Benzekry, arXiv:1009.2863 (2010), equation (8) and Definition 2.1.
