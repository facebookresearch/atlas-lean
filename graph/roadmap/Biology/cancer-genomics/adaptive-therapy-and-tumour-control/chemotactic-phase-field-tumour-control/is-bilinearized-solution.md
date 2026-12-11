# Bilinearized tumour state system

Given linearized solutions `(ηʰ, ξʰ, θʰ)` and
`(ηᵏ, ξᵏ, θᵏ)` at `ū` in directions `h` and `k`, `(ν, ψ, ρ)` solves the bilinearized system if
it solves the linear system `IsAuxLinearSolution` with sources
`f₁ = P'(φ̄) ξᵏ (θʰ - χ ξʰ - ηʰ) + P''(φ̄) ξᵏ ξʰ (σ̄ + χ(1 - φ̄) - μ̄)
 + P'(φ̄) ξʰ (θᵏ - χ ξᵏ - ηᵏ) - 𝕙''(φ̄) ξᵏ ξʰ ū₁ - 𝕙'(φ̄) ξʰ k₁ - 𝕙'(φ̄) ξᵏ h₁`,
`f₂ = -F⁽³⁾(φ̄) ξʰ ξᵏ` and
`f₃ = -(P'(φ̄) ξᵏ (θʰ - χ ξʰ - ηʰ) + P''(φ̄) ξᵏ ξʰ (σ̄ + χ(1 - φ̄) - μ̄)
 + P'(φ̄) ξʰ (θᵏ - χ ξᵏ - ηᵏ))`,
which is (4.78)–(4.84) (the case `λ₁ = λ₃ = 1`, `λ₂ = λ₄ = 0` of (4.6)–(4.10)).

## Sources

- P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 4, (4.78)–(4.84) and Theorems 4.7–4.8.
