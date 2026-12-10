# Limit adjoint system

For a control `u` with state `S`, the quadruple `A = (p, q, r, Λ)`
satisfies, with witnesses `pt = ∂ₜp`, `rt = ∂ₜr`, gradients `Dp, Dq, Dr` and second derivatives
`D2p, D2r`: `p, r ∈ X = H¹(0, T; L²(Ω)) ∩ L^∞(0, T; H¹(Ω)) ∩ L²(0, T; W₀) ∩ L^∞(Q)`, continuous
into `L²(Ω)`; `q ∈ L^∞(0, T; L²(Ω)) ∩ L²(0, T; H¹(Ω))`; `|Λ ψ| ≤ C ‖ψ‖_𝒬` for some `C` and every
`𝒬`-test function `ψ`; for every `𝒬`-test function `ψ`, (5.54)
`Λ ψ = -∬ (p + βq) ∂ₜψ + b₂ ∫_Ω (φ(T) - φ̂_Ω) ψ(T) - ∬ ∇q · ∇ψ + χ ∬ ∇r · ∇ψ -`
`∬ F₂''(φ) q ψ - ∬ h'(φ) u₁ p ψ + ∬ P'(φ)(σ + χ(1 - φ) - μ)(p - r) ψ -`
`χ ∬ P(φ)(p - r) ψ + b₁ ∬ (φ - φ̂_Q) ψ`;
`∬ (-α ∂ₜp ψ + ∇p · ∇ψ - q ψ + P(φ)(p - r) ψ) = 0` (5.55) and
`∬ (-∂ₜr ψ + ∇r · ∇ψ - χ q ψ - P(φ)(p - r) ψ) = 0` (5.56) for every Neumann test function `ψ`;
and `α p(T) = 0`, `r(T) = 0` a.e. in `Ω` (5.57). Derivatives of `F₂, h, P` are `deriv`.

## Sources

- P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), Theorem 5.2 (i) and the system (5.54)–(5.57).
