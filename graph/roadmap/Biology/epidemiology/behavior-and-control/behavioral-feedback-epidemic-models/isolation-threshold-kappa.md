# The isolation threshold of the presymptomatic-spread mean-field game in the form `κ < α`

Let `m` be agent parameters (rates `λ^{SA}`, `λ^{AI}`, `λ^{AR}`, `λ^{IR}`, `λ^{ID} ≥ 0`, health
costs `c^h(a)`, `c^h(i)`, discount `γ > 0`, terminal cost `φ`) with no baseline infection,
`η = 0`; `φ̄(i) = (c^h(i) + λ^{IR} φ(r) + λ^{ID} φ(d)) / (γ + λ^{IR} + λ^{ID})` and
`φ̄(a) = (c^h(a) + λ^{AI} φ̄(i) + λ^{AR} φ(r)) / (γ + λ^{AI} + λ^{AR})`. Let the mean field be
constant: `β_t = β ≥ 0` and `α_t = α < 1`. Write `κ = λ^{SA} β φ̄(a)`, `δ_x` for the unit initial
weight on the state `x`, "`U ≡ c`" for the stationary feedback law with activity `c` in `s` and
`0` in every other state, "optimal with value `v`" for `IsOptimalFrom`, and "a.e." for almost
every `t > 0`.

1. Infected agents isolate: from `δ_a` and from `δ_i`, `U ≡ 0` is optimal with value `φ̄(a)`,
   resp. `φ̄(i)`, and every state–activity law from `δ_a`, resp. `δ_i`, with that cost has
   `μ_t(a) = μ_t(i) = 0` a.e.
2. If `κ < α`, then `U ≡ 1` is optimal from `δ_s` with value `(κ - α) / (λ^{SA} β + γ)`, and
   every state–activity law from `δ_s` with that cost has `μ_t(s) = ρ_t(s)` and
   `μ_t(a) = μ_t(i) = 0` a.e.
3. If `α ≤ κ`, then `U ≡ 0` is optimal from `δ_s` with value `0`, and every state–activity law
   from `δ_s` with cost `0` has `μ_t(a) = μ_t(i) = 0` a.e., and `μ_t(s) = 0` a.e. if `α < κ`.
4. If `λ^{SA} φ̄(a) > 0`, then, with `β^crit = α / (λ^{SA} φ̄(a))`: `β < β^crit` exactly when
   `κ < α`, `β = β^crit` exactly when `κ = α`, and `β > β^crit` exactly when `κ > α`.

Derived here, not the source's: S. Y. Olmez, S. Aggarwal, J. W. Kim, E. Miehling, T. Başar,
M. West and P. G. Mehta, "Modeling Presymptomatic Spread in Epidemics via Mean-Field Games",
arXiv:2111.10422v1, Section III.A, Proposition 1 and Remark 4, state the threshold as `β̄` against
`β^crit = ᾱ / (λ^{SA} φ̄(a))`, in their model (`λ^{AR} = 0`, `c^h(a) = 0`, `c^h(i) = 1`) and under
`λ^{SA}, λ^{AI} > 0` and `φ̄(i) > 0` (`isolation_threshold_and_equilibrium`). The comparison of
`κ` with `α` needs none of these, and item 4 relates it to `β^crit` in each case.
