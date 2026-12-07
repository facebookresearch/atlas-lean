# Linear system around a state of the tumour model

For a control `ū` with state
`(μ̄, φ̄, σ̄)` and sources `f₁, f₂, f₃`, `(μ, φ, σ)` solves the linear system if it has time
derivatives with zero initial values and Neumann Laplacians `Lμ, Lφ, Lσ` in `L²(Q)` such that
almost everywhere in `Q`
`α μₜ + φₜ - Lμ = P(φ̄)(σ - χ φ - μ) + P'(φ̄)(σ̄ + χ(1 - φ̄) - μ̄) φ - 𝕙'(φ̄) ū₁ φ + f₁`,
`β φₜ - Lφ - μ = χ σ - F''(φ̄) φ + f₂`,
`σₜ - Lσ + χ Lφ = -P(φ̄)(σ - χ φ - μ) - P'(φ̄)(σ̄ + χ(1 - φ̄) - μ̄) φ + f₃`.
It encodes the source's system (4.6)–(4.10) with `λ₁ = 1`, `λ₄ = 0` and the sources
`-λ₂ 𝕙(φ̄) h₁ + λ₃ f₁`, `λ₃ f₂`, `λ₂ h₂ + λ₃ f₃` written as `f₁, f₂, f₃`.

## Sources

- P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 4, (4.6)–(4.10) and Lemma 4.1.
