# Vanishing-permeability limit of the Cahn–Hilliard–Darcy tumour model

**Vanishing-permeability limit of the Cahn–Hilliard–Darcy tumour model** (Garcke and Lam,
Theorem 2.3). Let `Ω ⊆ ℝ³` be a bounded domain with `C³` boundary (`IsBoundedC3Domain Ω`), let
`T > 0`, let the data `M` satisfy Assumption 2.1 (A4) and (A6) (`DataAssumptions M Ω T`) with
`Γ_v = 0`, and let `χ` satisfy `CoefficientAssumptions M χ`. Let `Kₙ, bₙ ∈ (0, 1]` tend to `0`,
and let `Sₙ` be weak solutions with the regularity (2.13) (`RegularWeakSolution` with exponents
`8/5, 5, 5/4, 8/5, 8/7`) for the parameters `Kₙ`, `χ`, `bₙ`, with components `φₙ, μₙ, σₙ, pₙ`
and velocity `vₙ`, whose estimate quantities (2.14) (`normSum`) are bounded by one finite
constant `C`. Then along a subsequence `nⱼ` there is a limit `(φ, μ, σ, p)` that solves the
Cahn–Hilliard–nutrient system without convection: a `RegularWeakSolution` with `K = 0`, `b = 0`
and velocity `0` (so `v = -K(…) = 0`, and with `Γ_v = 0` the pressure equation is
`∫ ∇p · ∇ζ = ∫ (μ + χ σ) ∇φ · ∇ζ`), with `∂ₜφ, ∂ₜσ ∈ L²(0, T; (H¹)*)`, the nutrient equation
tested against `H¹`, `p ∈ L^{8/5}(0, T; H¹ ∩ L²₀) ∩ L^{8/7}(0, T; H²)`, and `φ(0) = φ₀`,
`σ(0) = σ₀`. Moreover `φₙⱼ, μₙⱼ, σₙⱼ, pₙⱼ` and their weak derivatives of orders up to `3`, `1`,
`1` and `2` converge to those of the limit against test functions on `(0, T) × Ω`, the pairings
`∫₀ᵀ θ ⟨∂ₜφₙⱼ, ζ⟩` (`ζ ∈ H¹`) and `∫₀ᵀ θ ⟨∂ₜσₙⱼ, ζ⟩` (`ζ ∈ W^{1,5}`) converge for
`θ ∈ C_c^∞((0, T))`, and the velocity tends to `0` strongly:
`∑ᵢ ‖vₙⱼ,ᵢ‖_{L²(L²)} + ∑ᵢ ‖vₙⱼ,ᵢ‖_{L^{8/7}(H¹)} → 0`.

## Sources

- H. Garcke and K. F. Lam, arXiv:1608.08758v2, Theorem 2.3 and Section 6.1.
