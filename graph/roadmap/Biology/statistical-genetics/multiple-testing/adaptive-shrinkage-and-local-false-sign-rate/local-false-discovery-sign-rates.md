# Bounds on the local false sign rate and optimality of its mean

For arbitrary nonnegative scales `σ` and standard errors `s`, arbitrary real weights `πHat`, and
observations `x` such that each posterior is a probability measure (`hprob`), each effect's local
false discovery rate `lfdr` (posterior probability of a null effect) and local false sign rate
`lfsr` (posterior probability of a wrong sign declaration) satisfy
`lfdr ≤ lfsr ≤ 1/2 + 1/2 * lfdr`. For a nonempty set `Γ` of effects with declared signs, the mean
`lfsr` over `Γ` is the least posterior mean sign-error rate over `Γ` that a choice of sign
declarations achieves, and some choice attains it.

In particular, this applies to the adaptive shrinkage model with fitted simplex weights `πHat`,
though neither the simplex constraint nor strict positivity of `σ, s` is assumed: only `hprob`
is required (with `Γ.Nonempty` so the mean is well defined).

## Sources

- M. Stephens, "False discovery rates: a new deal", Biostatistics 18 (2017), 275–294, https://doi.org/10.1093/biostatistics/kxw041, Section 2, Equations (2.1)–(2.8). The source defines `lfdr` and `lfsr` (Equations (2.6) and (2.7)), notes `lfdr ≤ lfsr`, and gives an average over `Γ` (Equation (2.8)) as an estimate of the proportion of sign errors; the upper bound `lfsr ≤ 1/2 + 1/2 * lfdr` and the optimality of the mean `lfsr` over sign declarations are not stated there.
