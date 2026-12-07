# Without infectious activity, being active when susceptible and isolating when infected is optimal in the presymptomatic-spread mean-field game

**Without infectious activity, being active when susceptible and isolating when infected is
optimal in the presymptomatic-spread mean-field game.** Let `m` be agent parameters with no
baseline infection, `η = 0`, let the infectious activity be `β_t = 0`, and let `α` be a measurable
activity reward with `0 ≤ α_t ≤ 1` for `t ≥ 0`. From every nonnegative initial weights `p₀`, the
stationary feedback law with activity `1` in `s` and `0` in every other state (`isolatingLaw 1`)
is optimal with some value (`IsOptimalFrom`), over all state–activity laws. This holds in
particular under the mean field of the isolating equilibrium of
`isolation_threshold_and_equilibrium` (item 6), whose reward `∑_θ p(θ) (ρ_0(s; θ) + ρ_t(r; θ))`
lies in `[0, 1]`.

## Sources

- S. Y. Olmez, S. Aggarwal, J. W. Kim, E. Miehling, T. Başar, M. West and P. G. Mehta, "Modeling Presymptomatic Spread in Epidemics via Mean-Field Games", arXiv:2111.10422v1, Proposition 2(1) (in the fully observed mean-field equilibrium, the optimal control of a single agent is this stationary law), stated there for the equilibrium's reward; the statement for every measurable reward in `[0, 1]` and every nonnegative initial weights is ours.
