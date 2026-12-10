# Lower bound on the mean first coalescence time (Eq. (31))

For `0 < γ`, `0 < N` and
natural `n ≥ 2`, the mean first-coalescence time of `n` lineages under the population size
`N(s) = N e^{-γ s}`, `firstCoalMean N(·) n = ∫_0^∞ exp(-C(n, 2) cumRate N(·) s) ds`, satisfies
`γ⁻¹ (log (2 N γ / (n (n - 1))) - 1) ≤ firstCoalMean N(·) n`.

## Sources

- R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 3, Eq. (31) (the integrand is the tail `P(T_n > t) = exp(-(n (n - 1) / (2 N γ)) (e^{γ t} - 1))` of the first coalescence time, read from Eq. (29)).
