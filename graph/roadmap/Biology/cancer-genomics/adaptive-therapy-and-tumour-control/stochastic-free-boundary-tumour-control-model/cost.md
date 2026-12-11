# Cost functional of the tumour control problem

`J = ∫₀¹ ∫₀ᵀ ρ² (λ₁ p² + λ₂ q² + (u₁ - r₁*)² + (u₂ - r₂*)²) dτ dρ
  + ∫₀ᵀ ((c̄ - r₃*)² + (w̄ - r₄*)²) dτ`
for proliferating and quiescent densities `p`, `q`, interior controls `u₁`, `u₂` and boundary
controls `c̄`, `w̄`, with the weights and targets of `W`; the integrals are Lebesgue integrals
(`0` for a non-integrable integrand).

## Sources

- S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789, arXiv:2307.09574, Section 4, cost functional `J` before equation (53).
