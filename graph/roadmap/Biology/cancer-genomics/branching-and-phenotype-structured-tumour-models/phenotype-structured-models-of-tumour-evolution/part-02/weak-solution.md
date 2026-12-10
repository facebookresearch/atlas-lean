# Weak solution of the Cahn–Hilliard–Darcy system (Definition 2.1)

For the data `M`,
permeability `K`, chemotaxis coefficient `χ`, boundary constant `b`, domain `Ω`, horizon `T` and
exponents `sφ`, `ℓ`, `sσ`, `kp`, a weak solution `(φ, μ, σ, v, p)` (with velocity components
`v i`) carries derivative witnesses `Dφ`, `Dμ`, `Dσ`, `Dp`, the nutrient trace `trσ` on `∂Ω`, and
the time-derivative pairings `φt`, `σt`, with:

* `φ ∈ L^∞(0, T; H¹) ∩ L²(0, T; H³)` and `∂ₜφ ∈ L^{sφ}(0, T; (H¹)*)` with `φ(0) = φ₀`;
* `σ ∈ L^∞(0, T; L²) ∩ L²(0, T; H¹)` and `∂ₜσ ∈ L^{sσ}(0, T; (W^{1,ℓ})*)` with `σ(0) = σ₀`
  tested against `W^{1,ℓ}`; `trσ` is Borel measurable and is the trace of `σ t` for almost
  every `t`;
* `μ ∈ L²(0, T; H¹)`, `p ∈ L^{kp}(0, T; H¹)` with `∫_Ω p(t) = 0`, and each
  `v i ∈ L²(0, T; L²)`.

For almost every `t` and every `ζ ∈ H¹` (witness `Dζ`), `ϕ ∈ W^{1,ℓ}` (witness `Dϕ`, trace
`g`) and `w ∈ L²(Ω)ᵈ`, with `∂ᵢ` read from the witnesses:

* `⟨∂ₜφ, ζ⟩ = ∫_Ω -m(φ) ∇μ · ∇ζ + Γ_φ(φ, μ, σ) ζ + φ v · ∇ζ`;
* `∫_Ω μ ζ = ∫_Ω A Ψ'(φ) ζ + B ∇φ · ∇ζ - χ σ ζ`;
* `⟨∂ₜσ, ϕ⟩ = ∫_Ω -n(φ) (D ∇σ - χ ∇φ) · ∇ϕ - 𝒮(φ, μ, σ) ϕ + σ v · ∇ϕ` plus the boundary
  term `∫_{∂Ω} b (σ_∞ - trσ) g dℋ^{d-1}`;
* `∫_Ω ∇p · ∇ζ = ∫_Ω K⁻¹ Γ_v ζ + (μ + χ σ) ∇φ · ∇ζ`;
* `∫_Ω v · w = ∫_Ω -K (∇p - (μ + χ σ) ∇φ) · w`.

Definition 2.1 is the case `d = 3`, `sφ = 8/5`, `ℓ = 5`, `sσ = 5/4`, `kp = 8/5`. In the pressure
equation `K⁻¹` is Lean's `1 / K`, which is `0` at `K = 0`.

## Sources

- H. Garcke and K. F. Lam, arXiv:1608.08758v2, Definition 2.1, (2.12a)–(2.12e).
