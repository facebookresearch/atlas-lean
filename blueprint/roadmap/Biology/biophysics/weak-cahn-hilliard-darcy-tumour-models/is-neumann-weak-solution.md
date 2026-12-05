# Weak solution, Neumann closure

`(φ, μ, σ, v, p)` satisfies `CommonPart` and, with
derivative families `Dμ`, `Dp`, a boundary trace `τp` and a pairing `w = ∂ₜφ`:
`∂ₜφ ∈ L^{8/5}(0,T;(H¹)*)`; `μ ∈ L²(0,T;H¹)`; `p ∈ L^{8/5}(0,T;H¹)` with trace `τp ∈ L²(Σ)`;
and for a.e. `t ∈ (0, T)`

* `0 = ⟨∂ₜφ, ζ⟩ + ∫_Ω m(φ) ∇μ · G + (∇φ · v) ζ + Γ_v(φ, σ) φ ζ - Γ_φ(φ, σ) ζ` for
  `ζ ∈ H¹(Ω)` with weak gradient `G`, the integrand being integrable;
* the identities of `RobinDarcy`.

## Sources

- H. Garcke, K. F. Lam, *On a Cahn–Hilliard–Darcy system for tumour growth with solution dependent source terms*, arXiv:1611.00234v2 (2018), Definition 2.3, (2.3).
