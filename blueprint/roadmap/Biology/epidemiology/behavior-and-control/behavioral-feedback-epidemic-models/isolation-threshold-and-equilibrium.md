# Threshold activity and isolating equilibrium in the presymptomatic-spread mean-field game

Let `m` be agent parameters in the first source's model: no baseline infection, `η = 0`, no
transition `a → r`, `λ^{AR} = 0`, and no health cost in `a`, `c^h(a) = 0`; with rates
`λ^{SA} > 0`, `λ^{AI} > 0`, `λ^{IR}`, `λ^{ID} ≥ 0`, health cost `c^h(i)`, discount `γ > 0` and
terminal cost `φ`, such that `φ̄(i) = (c^h(i) + λ^{IR} φ(r) + λ^{ID} φ(d)) / (γ + λ^{IR} + λ^{ID})`
is positive. Let the mean field be constant: `β_t = β̄ ≥ 0` and `α_t = ᾱ < 1`, and let
`β^crit = ᾱ / (λ^{SA} φ̄(a))`. Write `δ_x` for the unit initial weight on the state `x`,
"`U ≡ c`" for the stationary feedback law with activity `c` in `s` and `0` in every other state,
"optimal with value `v`" for `IsOptimalFrom`, and "a.e." for almost every `t > 0`.

1. `φ̄(a) = λ^{AI} φ̄(i) / (γ + λ^{AI})` (`phiBarA`).
2. Infected agents isolate: from `δ_a` and from `δ_i`, `U ≡ 0` is optimal with value `φ̄(a)`,
   resp. `φ̄(i)`, and every state–activity law from `δ_a`, resp. `δ_i`, with that cost has
   `μ_t(a) = μ_t(i) = 0` a.e.
3. If `β̄ < β^crit`, then `U ≡ 1` is optimal from `δ_s` with value
   `(λ^{SA} β̄ φ̄(a) - ᾱ) / (λ^{SA} β̄ + γ)`, and every state–activity law from `δ_s` with that
   cost has `μ_t(s) = ρ_t(s)` and `μ_t(a) = μ_t(i) = 0` a.e.
4. If `β̄ > β^crit`, then `U ≡ 0` is optimal from `δ_s` with value `0`, and every state–activity
   law from `δ_s` with cost `0` has `μ_t(s) = μ_t(a) = μ_t(i) = 0` a.e.
5. If `β̄ = β^crit`, then `U ≡ 0` is optimal from `δ_s` with value `0`, and every state–activity
   law from `δ_s` with cost `0` has `μ_t(a) = μ_t(i) = 0` a.e.
6. For a countable type `Θ` of attributes with a probability mass function `p` (weights
   `p(θ) ≥ 0` with sum `1`), agent parameters `m θ` with no baseline infection and initial
   weights `ρ₀(·; θ) ≥ 0` summing to `1`, there are state weights `ρ` with `ρ_0 = ρ₀` such that
   `U ≡ 1` for every attribute, with `β = 0` and `α_t = ∑_θ p(θ) (ρ₀(s; θ) + ρ_t(r; θ))`, is a
   mean-field equilibrium (`IsMeanFieldEquilibrium`: each attribute's law is optimal from its
   initial weights given `(β, α)`, and `β` and `α` are the `p`-weighted activities of the
   infectious agents and of the population, the recovered counted as active);
   `0 ≤ α_t ≤ 1` for all `t ≥ 0`; and `ρ_t(s; θ) = ρ₀(s; θ)` for all `t ≥ 0`.

## Sources

- S. Y. Olmez, S. Aggarwal, J. W. Kim, E. Miehling, T. Başar, M. West and P. G. Mehta, "Modeling Presymptomatic Spread in Epidemics via Mean-Field Games", arXiv:2111.10422v1: Section II.A and Fig. 1 (the model, with `c^h(a) = 0` and `c^h(i) = 1`), Section III.A (items 1 and 2: `φ̄(a)`, and the optimal action `U^opt = 0` of an infected agent, with values `φ̄(i)` and `φ̄(a)`), Proposition 1 (items 3–5, under `λ^{SA}, λ^{AI} > 0` and `φ̄(i) > 0`: the optimal control of a susceptible agent is `U^opt = 1` if `β̄ < β^crit` and `U^opt = 0` if `β̄ ≥ β^crit`, with its value; the source takes the optimal control to be unique, Section III.A and Remark 2), Remark 4 (`β^crit`) and Proposition 2 in Section III.B (item 6). The source checks only that these controls attain the values: its Appendix A treats `β̄ < β^crit` and `β̄ > β^crit` by checking stationary solutions of the HJB equation. Not stated in the cited source: the almost-everywhere form of the uniqueness and its proof, a general `c^h(i)`, the statement without the source's `ᾱ > 0` and `β̄ < 1`, parameters per attribute and countably many attributes in item 6, and the optimisation over all state–activity laws, which include those of the source's controls adapted to `σ(X_t)`. Separate declarations: `isolation_threshold_kappa`, the threshold for general parameters with `η = 0` as the comparison of `λ^{SA} β̄ φ̄(a)` with `ᾱ` (derived here); `cost_eq_zero_at_threshold`, that at the threshold every law of a susceptible agent whose infected states isolate is optimal (derived here); and `isOptimalFrom_noInfection`, the optimality of the equilibrium's feedback law from every nonnegative initial law (after Proposition 2(1)).
