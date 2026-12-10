# Weak solution, Dirichlet closure

`(φ, μ, σ, v, q)` satisfies `CommonPart` and, with
derivative families `Dμ`, `Dq` and a pairing `w = ∂ₜφ`: `∂ₜφ ∈ L^{8/5}(0,T;(H¹)*)`;
`μ ∈ L²(0,T;H¹)`; `q ∈ L^{8/5}(0,T;H¹₀)`; and for a.e. `t ∈ (0, T)`

* `0 = ⟨∂ₜφ, ζ⟩ + ∫_Ω m(φ) ∇μ · G - φ v · G - Γ_φ(φ, σ) ζ` for `ζ ∈ H¹(Ω)` with gradient `G`;
* `0 = ∫_Ω K ∇q · G - Γ_v(φ, σ) ξ + K φ ∇(μ + χσ) · G` for `ξ ∈ H¹₀(Ω)` with gradient `G`;
* `0 = ∫_Ω (v + K ∇q + K φ ∇(μ + χσ)) · y` for `y ∈ L²(Ω)^d`,

each integrand being integrable on `Ω`.

## Sources

- H. Garcke, K. F. Lam, *On a Cahn–Hilliard–Darcy system for tumour growth with solution dependent source terms*, arXiv:1611.00234v2 (2018), Definition 2.1, (2.1a)–(2.1e).
