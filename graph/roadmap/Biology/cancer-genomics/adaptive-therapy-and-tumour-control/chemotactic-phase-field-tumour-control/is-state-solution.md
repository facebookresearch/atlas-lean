# Strong solution of the chemotactic tumour state system

`(μ, φ, σ)` is a strong solution
for the control `u = (u₁, u₂)` if there are time derivatives `μₜ, φₜ, σₜ`, spatial weak partial
derivatives and Neumann Laplacians `Lμ, Lφ, Lσ` (`HasWeakTimeDerivInitial` with the initial data
`μ₀, φ₀, σ₀`, `HasNeumannLaplacian`) such that almost everywhere in `Q`
`α μₜ + φₜ - Lμ = P(φ) (σ + χ (1 - φ) - μ) - 𝕙(φ) u₁`,
`β φₜ - Lφ + F'(φ) = μ + χ σ`,
`σₜ - Lσ = -χ Lφ - P(φ) (σ + χ (1 - φ) - μ) + u₂`,
and moreover `μ, σ ∈ L^∞(Q)`, `φ` is continuous on `Q̄` and `φ(Q̄) ⊆ (r₋, r₊)`. The
homogeneous Neumann conditions (1.5) enter through the Neumann identity of
`HasNeumannLaplacian`.

## Sources

- P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, (1.2)–(1.6), and Theorem 2.3, (2.35)–(2.37) and (2.39).
