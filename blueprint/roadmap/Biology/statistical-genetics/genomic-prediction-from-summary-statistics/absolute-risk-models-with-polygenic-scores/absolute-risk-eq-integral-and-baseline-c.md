# Competing-risk absolute risk from cause-specific hazards, with baseline calibration

For a person with covariates `z`, `μ` is the event law, `τ` is the age of the first disease or
other-cause death,
and `disease = true` marks disease as that first event. The disease hazard is proportional,
`I u w = I₀ u * relativeRisk β w` for every age `u` and covariate vector `w`, and the horizon
`s` is nonnegative. Only events through `a + s` matter;
no event by that age may be recorded by any larger value of `τ`. The two hazard-balance
assumptions express cause-specific incidence as hazard times the probability of remaining
free of both events, without an independence assumption. Nonnegative, interval-integrable
hazards, measurable observations, nonzero conditioning probabilities, and a finite relative
risk mean make the source's probabilities and integrals well-defined.

The conditional disease probability is the displayed absolute-risk integral, and survival
uses the sum of disease and mortality hazards. A unit increase in coordinate `k`, holding
the other coordinates fixed, multiplies the hazard by `exp (β k)`. For the underlying
population `ν`, the registry incidence is averaged after restricting to the at-risk set;
this yields both the population-incidence identity and recovery of the baseline hazard.

The last clause permits replacing the at-risk law by a chosen age-independent probability
law `F`, with calibration error controlled by its relative-risk mean error `ε`. In the
source this replacement is an approximation for relatively rare disease, fixed risk factors,
and modest disease and mortality effects. No quantitative threshold is supplied there, and
no exact age-invariance conclusion is asserted from those qualitative conditions.

## Sources

- N. Chatterjee, J. Shi and M. García-Closas, "Developing and evaluating polygenic risk prediction models for stratified disease prevention", Nature Reviews Genetics 17 (2016), 392–406, Box 1 and the absolute-risk estimation section, https://doi.org/10.1038/nrg.2016.27.
