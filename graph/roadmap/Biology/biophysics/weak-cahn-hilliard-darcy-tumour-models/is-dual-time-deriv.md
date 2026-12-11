# Weak time derivative in `L^p(0, T; V*)`

**Weak time derivative in `L^p(0, T; V*)`.** For a class `V` of test functions on `Ω`
(`H¹(Ω)` or `H¹₀(Ω)`) and `w t ζ` the pairing `⟨∂ₜφ(t), ζ⟩`:

1. for every `ζ ∈ V`, both `t ↦ ∫_Ω φ(t) ζ` and `t ↦ w t ζ` are integrable on `(0, T)`;
2. there is `c ∈ L^p(0, T)` such that for a.e. `t` the map `w t` is additive and homogeneous on
   `V` and `|w t ζ| ≤ c(t) (∫_Ω ζ² + |G|²)^{1/2}` for every `ζ ∈ V` with weak gradient `G`;
3. `∫₀ᵀ θ'(t) ∫_Ω φ(t) ζ dt = -∫₀ᵀ θ(t) w t ζ dt` for every `ζ ∈ V` and every
   `θ ∈ C_c^∞(ℝ)` with support in `(0, T)`.

## Sources

- H. Garcke, K. F. Lam, *On a Cahn–Hilliard–Darcy system for tumour growth with solution dependent source terms*, arXiv:1611.00234v2 (2018), Definitions 2.1–2.3 (`∂ₜφ` in `L^{8/5}(0,T;(H¹)*)` and in `L^{8/5}(0,T;H^{-1})`).
