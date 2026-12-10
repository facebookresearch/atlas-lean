# Right-hand side of the concentration adjoint equation

For a penalty parameter `ε`, a
density `y`, a supply `u` with concentration `s = drugConcentration M₀ u`, and adjoint states `p₁`,
`p₂`, the function
`τ ↦ d'(s(τ)) (y(τ), p₁(τ)) - M₀ p₂(τ) - ε⁻¹ (f₁'(s(τ)) + χ(s(τ), τ))`, where
`(y(τ), p₁(τ)) = ∫_Ω y(τ, x) p₁(τ, x) dx` and `f₁' + χ` is
`DrugWindowConcentration.penaltyGradient`. Equation (10) reads `-p₂' = (this)`.

## Sources

- A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an anti-tumor therapy model*, arXiv:2407.08345 (2024), Theorem 4, equation (10), https://doi.org/10.48550/arXiv.2407.08345.
