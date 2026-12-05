# Weak solution, Robin closure

`(φ, μ, σ, v, p)` satisfies `CommonPart` and, with
derivative families `Dμ`, `Dp`, a boundary trace `τp` and a pairing `w = ∂ₜφ`:
`∂ₜφ ∈ L^{8/5}(0,T;H^{-1})` (pairing with `H¹₀(Ω)`); `μ ∈ L²(0,T;H¹₀)`;
`p ∈ L^{8/5}(0,T;H¹)` with trace `τp ∈ L²(Σ)`; and for a.e. `t ∈ (0, T)`

* `0 = ⟨∂ₜφ, ξ⟩ + ∫_Ω m(φ) ∇μ · G - φ v · G - Γ_φ(φ, σ) ξ` for `ξ ∈ H¹₀(Ω)` with gradient `G`,
  the integrand being integrable;
* the identities of `RobinDarcy`.

## Sources

- H. Garcke, K. F. Lam, *On a Cahn–Hilliard–Darcy system for tumour growth with solution dependent source terms*, arXiv:1611.00234v2 (2018), Definition 2.2, with the source term `Γ_φ` of the phase-field equation (1.1b).
