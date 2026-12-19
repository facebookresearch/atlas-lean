# Strong solution of the state system

`s = (u, P, φ, μ)` is a strong solution on `[0, T]` of
the Cahn–Hilliard–Darcy system with mass source `S`, control `R` and initial datum `φ₀`:
* regularity: `u ∈ L^∞(0, T; H¹(Ω))`, `P ∈ L^∞(0, T; H²(Ω) ∩ L²₀(Ω))`,
  `φ ∈ C([0, T]; H³(Ω)) ∩ L²(0, T; H⁵(Ω)) ∩ H¹(0, T; H¹(Ω))`,
  `μ ∈ C([0, T]; H¹(Ω)) ∩ L²(0, T; H³(Ω))` with `‖∂ₜμ‖_{L²(0,T;(H¹(Ω))')} < ∞` in the sense of
  `dualTimeDerivNorm`, `Ψ''(φ) = F''(φ) - Θ₀ ∈ L^∞(0, T; L^p(Ω))` for every `p ∈ [2, ∞)`, and
  `|φ| < 1` almost everywhere in `Q`;
* there are `∇P`, `∇φ`, `∇μ`, `∇u`, `Δφ`, `Δμ` and `∂ₜφ` in `L²(Q)` such that, for almost every
  `t`, `∇P(t)`, `∇φ(t)`, `∇μ(t)`, `∇u(t)` are weak partial derivatives and `Δφ(t)`, `Δμ(t)` weak
  Laplacians on `Ω` of `P(t)`, `φ(t)`, `μ(t)`, `u(t)`, `∂ₜφ` is a weak time derivative of `φ` on
  `Q`, and almost everywhere in `Q`:
  `ν(φ) u = -∇P + μ ∇φ`, `div u = S`, `∂ₜφ + div(φ u) = Δμ + S + R` and `μ = -Δφ + Ψ'(φ)`, with
  `Ψ'(s) = F'(s) - Θ₀ s`, `div u = ∂₀u₀ + ∂₁u₁` and `div(φ u)` expanded as `u · ∇φ + φ div u`;
* `u · n = ∂ₙ μ = ∂ₙ φ = 0` on `∂Ω` for almost every `t` (`HasZeroNormalComponentOn`,
  `HasZeroNormalDerivOn`), and `φ(0) = φ₀` almost everywhere in `Ω`.

## Sources

- M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), Theorem 3.1.
