# Weak solution of the state system (Definition 2.5)

For a control `χ = (χ₁, χ₂)`, the
state `s` satisfies:

* `φ ∈ H¹(0, T; L²(Ω)) ∩ L^∞(0, T; H¹(Ω)) ∩ L²(0, T; H²(Ω))` with `φ(0) = φ₀`, `0 ≤ φ ≤ N`, and
  `∫_Ω ∂ₜφ η + ∇φ · ∇η = ∫_Ω U(φ, σ, z, χ₁) η` for a.e. `t` and every test `η`;
* `σ ∈ L²(0, T; H¹(Ω))`, every slice `σ(t)` (`t ∈ [0, T]`) in `L²(Ω)`, `0 ≤ σ ≤ M` for some `M`,
  with boundary trace `σb ∈ L²((0, T) × ∂Ω)` (Gauss–Green:
  `∫_Ω σ div Φ + ∇σ · Φ = ∫_{∂Ω} σb Φ · ν` for a.e. `t` and test fields `Φ`), and, for every
  `t ∈ [0, T]` and test `η`, the time-integrated form of (2.26b) with `σ(0) = σ₀`:
  `∫_Ω σ(t) η - ∫_Ω σ₀ η + ∫₀ᵗ (∫_Ω ∇σ · ∇η + K η - χ₂ S η + ∫_{∂Ω} (σb - σ_Γ) η) = 0`;
* `u ∈ W^{1,∞}(0, T; H¹(Ω)^d)` with `u(0) = u₀`, velocity `w(t) ∈ H¹₀(Ω)^d` for a.e. `t`, and
  `∫_Ω [𝔸 ε(w) + 𝔹(φ, z) ε(u)] : ε(θ) = ∫_Ω f · θ` for a.e. `t` and `θ ∈ C_c^∞(Ω)^d`;
* `z ∈ H¹(0, T; L²(Ω)) ∩ L^∞(0, T; H¹(Ω)) ∩ L²(0, T; H²(Ω))` with `z(0) = z₀`, `0 < z < 1`,
  `β(z) ∈ L²(Q)`, and
  `∫_Ω ∂ₜz η + ∇z · ∇η + β(z) η + π(z) η = ∫_Ω (ι - Ψ(x, φ, ε(u))) η` for a.e. `t` and every
  test `η`.

Test functions `η`, `Φᵢ` are `C^∞` compactly supported on `ℝᵈ`; `θᵢ ∈ C_c^∞(Ω)`.

## Sources

- G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, Definition 2.5, equations (2.26a)–(2.26d).
