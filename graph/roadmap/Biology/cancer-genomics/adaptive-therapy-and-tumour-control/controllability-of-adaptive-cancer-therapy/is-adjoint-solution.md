# Weak solution of the adjoint system

For the reference state `(φ̄, μ̄, σ̄)`, weights
`l₁, l₂` and measurements `φm, σm`, `(p, q, r)` solves the adjoint system when there are `Dp`,
`Lp`, `Dr` with `p, r ∈ C⁰([0, T]; L²(Ω))`, the final conditions `p T = l₁ (φ̄ T - φm)` and
`r T = l₂ (σ̄ T - σm)` a.e. in `Ω`, `p ∈ L²(0, T; W)` with gradient `Dp` and Laplacian `Lp`,
`q ∈ L²(Q_T)`, `r ∈ L²(0, T; H¹(Ω))` with gradient `Dr`, `q = -Lp + P(φ̄) (p - r)` a.e. in `Q_T`,
and for every `θ ∈ C_c^∞(0, T)`:

* `∫₀ᵀ θ' (p, w) - ∫₀ᵀ θ (q, Lw) - χ ∫₀ᵀ θ (∇r, ∇w) +`
  `∫₀ᵀ θ (F''(φ̄) q + χ P(φ̄) (p - r) - A (p - r) + c h'(φ̄) p, w) = 0` for every `w ∈ W`
  with gradient `Dw` and Laplacian `Lw`, where `A` is `linCoeff`;
* `∫₀ᵀ θ' (r, v) + ∫₀ᵀ θ (∇r, ∇v) + ∫₀ᵀ θ (-χ q - P(φ̄) (p - r) + r, v) = 0` for every
  `v ∈ H¹(Ω)` with gradient `Dv`.

These conditions encode the time-integrated weak forms of the backward system
`-∂ₜp - Δq + F''(φ̄) q + χ Δr + χ P(φ̄)(p - r) - A (p - r) + c h'(φ̄) p = 0`,
`-q - Δp + P(φ̄)(p - r) = 0`, `-∂ₜr - Δr - χ q - P(φ̄)(p - r) + r = 0` with homogeneous Neumann
conditions. The variational signs follow the strong form (5.31): the `χ Δr` term gives
`-χ (∇r, ∇w)`, in agreement with the adjoint (transpose) of the linearised system.

## Sources

- Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925, (5.31)–(5.35) and Theorem 5.6 (variational form (5.36)–(5.38)).
