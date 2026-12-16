# Weak solution of the backward adjoint system

For weights `α₁, α₂`, targets `φ_Ω`, `φ_Q`
and a state `s = (u*, P*, φ*, μ*)`, `a = (w, π, ρ, ζ)` is a weak solution of the adjoint system
(5.27)–(5.34) with the regularity (5.35)–(5.36) of the source's Lemma 5.2:
* `ρ ∈ C([0, T]; H¹(Ω)) ∩ L²(0, T; H³(Ω))` with `‖∂ₜρ‖_{L²(0,T;(H¹(Ω))')} < ∞` in the sense of
  `dualTimeDerivNorm`, `ζ ∈ L²(0, T; H¹(Ω))`, `w ∈ L²(0, T; H¹(Ω))`,
  `π ∈ L²(0, T; H²(Ω) ∩ L²₀(Ω))`;
* there are `∇π`, `∇ρ`, `∇ζ`, `∇φ*`, `∇μ*`, `∇w`, `Δρ`, `Δπ` and `Δφ*` in `L²(Q)` that are, for
  almost every `t`, weak partial derivatives and weak Laplacians on `Ω` of the corresponding
  functions at time `t`, such that almost everywhere in `Q`: `ν(φ*) w = ∇π - ρ ∇φ*`, `div w = 0`,
  `Δπ = div(ρ ∇φ*) + ν'(φ*) ∇φ* · w` with `div(ρ ∇φ*) = ∇ρ · ∇φ* + ρ Δφ*`, and
  `ζ = Δρ + w · ∇φ*`;
* `∂ₙ ρ = w · n = ∂ₙ π = 0` on `∂Ω` for almost every `t`, and `ρ(T) = α₁ (φ*(T) - φ_Ω)` almost
  everywhere in `Ω`;
* the backward equation
  `-∂ₜρ - u* · ∇ρ + Δζ - Ψ''(φ*) ζ + w · ∇μ* + ν'(φ*) u* · w = α₂ (φ* - φ_Q)` with `∂ₙ ζ = 0`
  holds in the weak form (5.43), integrated in time against smooth functions `ψ` compactly
  supported in `(0, T) × ℝ²` (`IsTimeTestFunction`):
  `∬_Q (ρ ∂ₜψ - (u* · ∇ρ) ψ - ∇ζ · ∇ψ - Ψ''(φ*) ζ ψ + (w · ∇μ*) ψ + ν'(φ*) (u* · w) ψ)
    = ∬_Q α₂ (φ* - φ_Q) ψ`,
  where `Ψ''(s) = F''(s) - Θ₀`.

## Sources

- M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), the adjoint system (5.27)–(5.34), Lemma 5.2 with (5.35), (5.36) and the weak form (5.43), and Proposition 5.2.
