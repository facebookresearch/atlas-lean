# Common part of the weak formulations

With derivative families `Dφ` of `φ` and `Dσ` of
`σ - 1`: `φ ∈ L^∞(0,T;H¹) ∩ L²(0,T;H³)`; `v ∈ L²(Q)^d`; `σ - 1 ∈ L²(0,T;H¹₀)`;
`φ(0) = φ₀` (`AttainsInitialValue`); `0 ≤ σ ≤ 1` a.e. in `Q`; and for a.e. `t ∈ (0, T)`

* `0 = ∫_Ω (μ + χσ) ζ - A Ψ'(φ) ζ - B ∇φ · G` for every `ζ ∈ H¹(Ω)` with weak gradient `G`;
* `0 = ∫_Ω ∇σ · G + h(φ) σ ξ` for every `ξ ∈ H¹₀(Ω)` with weak gradient `G`,

where `∇φ = (Dφ (Pi.single i 1))ᵢ` and `∇σ = (Dσ (Pi.single i 1))ᵢ`, and each integrand is
integrable on `Ω`.

## Sources

- H. Garcke, K. F. Lam, *On a Cahn–Hilliard–Darcy system for tumour growth with solution dependent source terms*, arXiv:1611.00234v2 (2018), Definitions 2.1–2.3 (regularity, (2.1b), (2.1c)).
