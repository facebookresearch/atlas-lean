# Survival function of a lifetime with a constant hazard rate

Let `τ` be a measurable real
random variable under a probability measure `μ`, and let `T` and `κ` be real. Suppose that `τ` has
the constant hazard rate `κ` from `T`: for every `t ≥ T`, `μ(τ ≤ t) = ∫ u in T..t, κ * μ(τ > u)`.
Then `μ(τ > t) = exp (-κ (t - T))` for every `t ≥ T`.

## Sources

- derived here, from `measureReal_lt_eq_exp_of_hazard`.
