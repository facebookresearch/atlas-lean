# Vuong's statistic with a parameter-count correction

For `m` pointwise log-likelihood
ratios `ℓ i` of two non-nested models with `kME` and `kIND` free parameters,
`V = (∑ᵢ ℓ i) / (√m σ) - (log m / 2) (kME - kIND)`, where `σ = stdDev ℓ`: the log-likelihood
ratio standardized by `√m σ`, minus the correction `(log m / 2) (kME - kIND)` for the difference
in the numbers of free parameters, subtracted after the standardization as in the source's
equation (5). This differs from Vuong's (1989) adjusted statistic
`(∑ᵢ ℓ i - (log m / 2) (kME - kIND)) / (√m σ)`, which subtracts the correction before the
standardization. A large `V` favours the first model. In the degenerate cases `σ = 0` (all ratios
equal) and `m = 0` (no observation, where also `σ = 0`) the standardization divides by `0`, so by
Lean's `x / 0 = 0` the statistic reduces to the correction term
`-(log m / 2) (kME - kIND)`, which is `0` when `m = 0` (`Real.log 0 = 0`).

## Sources

- E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and Methods, "Testing for mutual exclusivity", equation (5), after Q. H. Vuong, Econometrica 57 (1989) 307–333.
