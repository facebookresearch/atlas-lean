# Birth Death Trans Prob

Transition probability `p_{n,m}(t ∣ lam, mu)` of a linear birth–death process
with per-capita birth rate `lam` and death rate `mu`: the probability that the
process started from `n` individuals has `m` individuals after time `t`. This is
Kendall's closed form, summing `birthDeathSummand` over the number of surviving
founders with parameters `birthDeathAlpha` and `birthDeathBeta`. For
`lam, mu ≥ 0` and `t ≥ 0` this is the process transition probability; the
definition is totalized to all real rates and times.
