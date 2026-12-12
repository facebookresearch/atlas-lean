# Value functions, critical activity and equilibrium of a fully observed rational agent

Let `m` be agent parameters (baseline infection rate `η ≥ 0`; rates `λ^{SA}`, `λ^{AI}`, `λ^{AR}`,
`λ^{IR}`, `λ^{ID} ≥ 0`; health costs `c^h(a)`, `c^h(i)`; discount `γ > 0`; terminal cost `φ`), with
`φ̄(i) = (c^h(i) + λ^{IR} φ(r) + λ^{ID} φ(d)) / (γ + λ^{IR} + λ^{ID})` and
`φ̄(a) = (c^h(a) + λ^{AI} φ̄(i) + λ^{AR} φ(r)) / (γ + λ^{AI} + λ^{AR})`, and let the activity
reward be a constant `α < 1`. Write `v_t(x)` for `valueFunction m β α x t`, `δ_x` for the unit
initial weight on the state `x`, "`U ≡ c`" for the stationary feedback law with activity `c` in
`s` and `0` in every other state, "optimal with value `v`" for `IsOptimalFrom`, and "a.e." for
almost every time `> 0`.

1. Let `β` be measurable with `0 ≤ β_t ≤ 1` for `t ≥ 0`. For `t ≥ 0`, under the shifted process
   `r ↦ β_{t+r}`, `U ≡ 0` is optimal from `δ_a` with value `φ̄(a)` and from `δ_i` with value
   `φ̄(i)`, so `v_t(a) = φ̄(a)` and `v_t(i) = φ̄(i)`, and every state–activity law from `δ_a`,
   resp. `δ_i`, with that cost has `μ_r(a) = μ_r(i) = 0` a.e.; and some feedback law is optimal
   from `δ_s` with value `v_t(s)`, so the least cost is attained by a feedback law, one of the
   source's admissible controls. The function `t ↦ v_t(s)` is continuous on `[0, ∞)` and solves
   the HJB equation
   `-v'_t(s) + (γ + η) v_t(s) = η φ̄(a) + min_{u ∈ [0, 1]} (λ^{SA} β_t (φ̄(a) - v_t(s)) - α) u`,
   in integral form on `[0, T]` for every `T ≥ 0` (`min_{u ∈ [0, 1]} B u = min 0 B`), and with a
   derivative at a.e. `t`.
2. Let `β_t = β̄ ≥ 0` be constant, and write `κ = λ^{SA} β̄ φ̄(a) γ`. If `κ < α (γ + η)`, then
   `U ≡ 1` is optimal from `δ_s` with value `((λ^{SA} β̄ + η) φ̄(a) - α) / (λ^{SA} β̄ + γ + η)`,
   which is `v_t(s)` for every `t`, and every state–activity law from `δ_s` with that cost has
   `μ_t(s) = ρ_t(s)` and `μ_t(a) = μ_t(i) = 0` a.e. If `α (γ + η) ≤ κ`, then `U ≡ 0` is optimal
   from `δ_s` with value `η φ̄(a) / (γ + η)`, which is `v_t(s)` for every `t`; every
   state–activity law from `δ_s` with that cost has `μ_t(a) = μ_t(i) = 0` a.e., and `μ_t(s) = 0`
   a.e. if `α (γ + η) < κ`; and if `α (γ + η) = κ`, every state–activity law from `δ_s` with
   `μ_t(a) = μ_t(i) = 0` a.e. has that cost. If `λ^{SA} φ̄(a) > 0`, then `κ < α (γ + η)` exactly
   when `β̄ < β̄^crit = α / (λ^{SA} φ̄(a)) (1 + η / γ)`.
3. For a finite type `Θ` of attributes with weights `p(θ)` and agent parameters `m θ`, every
   equilibrium of the infectious activity for the reward `α` (`IsEquilibriumForReward`) has
   `β_t = 0` a.e.; and for all initial weights `ρ₀(·; θ) ≥ 0` there are state weights `ρ` with
   `ρ_0 = ρ₀` such that `U ≡ 1` if `α ≥ 0`, and `U ≡ 0` if `α < 0`, for every attribute, with
   `β = 0`, is such an equilibrium, in which that law is optimal from every nonnegative initial
   law.

## Sources

- Olmez et al., arXiv:2206.02222v1: Proposition 1 with Table I in Section III.A (item 1; the source omits its proof), Proposition 3 in Section IV.A with its proof in Appendix A (item 2, under `φ̄(i) > 0`: the optimal control `U^opt = 1`, resp. `0`, and its value; the appendix checks stationary solutions of the HJB equation for `β̄ < β̄^crit` and `β̄ > β̄^crit`, through the comparison of `λ^{SA} β̄ γ φ̄(a)` with `α (γ + η)`), and Proposition 6 in Section V.A (item 3, the equilibrium `β_t = 0` for all `t ≥ 0`, as unique; the source omits its proof). Not stated in the cited source: the precise sense of the HJB equation (integral form and an almost-everywhere derivative, for measurable `β`) and its proof, by a contraction fixed point and a verification argument; the almost-everywhere uniqueness of the optimal activity, and its failure at `κ = α (γ + η)`; the threshold `κ < α (γ + η)` without `λ^{SA} φ̄(a) > 0`; the uniqueness of the equilibrium almost everywhere, not for all `t`; and the statement with `η ≥ 0`, a general `c^h`, and without the source's `φ̄(i) > 0` and `β̄ ≤ 1`.
