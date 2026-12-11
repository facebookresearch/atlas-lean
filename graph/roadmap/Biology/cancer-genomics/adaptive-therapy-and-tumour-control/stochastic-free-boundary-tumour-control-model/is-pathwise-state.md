# Pathwise solution of the controlled stochastic tumour system

Along the sample path `B`,
on the horizon `T` with Sobolev exponent `p`, the state `S = (c, w, p, q, a, η)` solves, with the
control `u = (u₁, u₂, c̄, w̄)`, the radial velocity `u(ρ, τ)` and the transport velocity `v(ρ, τ)`
of `S`:
`dc = (D₁ ρ⁻² ∂_ρ(ρ² ∂_ρ c) + u(1, τ) ρ ∂_ρ c - η² f(c, p, q) + u₁) dτ + c ∑ᵢ h¹ᵢ dBᵢ`,
`∂_ρ c(0, τ) = 0`, `c(1, τ) = c₁(τ) + c̄(τ)`, `c(ρ, 0) = c₀(ρ)`;
`dw = (D₂ ρ⁻² ∂_ρ(ρ² ∂_ρ w) + u(1, τ) ρ ∂_ρ w - η² g(w, p, q) + u₂) dτ + w ∑ᵢ h²ᵢ dBᵢ`,
`∂_ρ w(0, τ) = 0`, `w(1, τ) = w₁(τ) + w̄(τ)`, `w(ρ, 0) = w₀(ρ)`;
`dp + v ∂_ρ p dτ = G₁ dτ + p ∑ᵢ h³ᵢ dBᵢ`, and likewise `q` with `G₂, h⁴` and `a` with `G₃, h⁵`,
from `p₀, q₀, a₀`; and `dη = η u(1, τ) dτ + η dB_*`, `η(0) = η₀`. The nutrient and drug equations
are solved in the pathwise strong sense (`IsPathwiseParabolic`), the transport equations in the
pathwise classical sense (`IsPathwiseTransport`) and the radius equation pathwise
(`IsPathwiseScalar`).

## Sources

- S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789, arXiv:2307.09574, Section 4, equations (57)–(67), with Lemmas 3.1 and 3.2.
