# Weak time derivative in `L^s(0, T; (W^{1,ℓ}(Ω))*)` with initial value

**Weak time derivative in `L^s(0, T; (W^{1,ℓ}(Ω))*)` with initial value.** For
`u : (0, T) × Ω → ℝ`, an initial datum `u₀` and a pairing `ut t ζ` (the value of `∂ₜu(t)` on
`ζ`):

* `u₀ ∈ L²(Ω)`; `u` is almost everywhere strongly measurable on `Q = (0, T) × Ω`, `u t ∈ L²(Ω)`
  for almost every `t`, and `t ↦ ‖u t‖_{L²(Ω)}` lies in `L¹(0, T)`;
* for every `W^{1,ℓ}(Ω)` witness family `(ζ, D)`, `t ↦ ut t ζ` is almost everywhere strongly
  measurable on `(0, T)`, and `t ↦ dualNorm ℓ Ω (ut t)` lies in `L^s(0, T)`;
* for every such `ζ` and every `θ ∈ C_c^∞(ℝ)` with `tsupport θ ⊆ (-∞, T)`,
  `-∫₀ᵀ θ'(t) ∫_Ω u(t) ζ dt - θ(0) ∫_Ω u₀ ζ = ∫₀ᵀ θ(t) ut t ζ dt`.

The test functions `θ` need not vanish at `0`.

## Sources

- H. Garcke and K. F. Lam, arXiv:1608.08758v2, Definition 2.1 (`∂ₜφ ∈ L^{8/5}(0, T; (H¹)*)`, `∂ₜσ ∈ L^{5/4}(0, T; (W^{1,5})*)`, `φ(0) = φ₀` and `⟨σ(0), ζ⟩ = ⟨σ₀, ζ⟩` for `ζ ∈ H¹`); L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), §5.9.2 (weak time derivatives of `L^p(0, T; X)` functions).
