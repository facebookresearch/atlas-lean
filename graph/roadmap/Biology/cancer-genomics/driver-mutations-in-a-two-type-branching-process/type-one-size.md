# Size of the type-1 population

For interarrival times `e` and family noises `ω`,
`typeOneSize l₀ l₁ u₁ V₀ t (e, ω)` is the sum over `i` of
`popSize 1 1 (1 - l₁) (t - s_i) (ω i)` when `s_i = mutationTime l₀ u₁ V₀ e i ≤ t`, and of `0`
otherwise: family `i` is the birth–death cell tree of `BirthDeathTumourTree` with one founder,
birth rate `1` and death rate `1 - l₁`, observed `t - s_i` after its founding. The sum is
Mathlib's `tsum` (`0` for a series that is not summable).

## Sources

- H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, A two-type model and Limit theorems (the type-1 population `Z₁*(t)` with `a₁ = 1`).
