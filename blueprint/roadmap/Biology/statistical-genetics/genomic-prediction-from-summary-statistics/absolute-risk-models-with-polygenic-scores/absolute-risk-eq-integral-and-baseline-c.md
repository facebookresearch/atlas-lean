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

Write `P` for the real-valued conditional law `(atRiskMeasure μ τ a).real`, `m` for the
other-cause mortality hazard, and `F_a` for `atRiskCovariateLaw ν τpop X a`, where the
probability measure `ν` is the law of the underlying population, `τpop` its first-event age and
`X` its covariate vector. The hazard-balance assumptions say that for every `t` in `[a, a + s]`,
`P {τ ≤ t, disease = true} = ∫ u in a..t, I u z * P {u < τ}` and
`P {τ ≤ t, disease = false} = ∫ u in a..t, m u z * P {u < τ}`, and the registry incidence
`Ibar` is the at-risk mean `∫ ω, I a (X ω) ∂(atRiskMeasure ν τpop a)`. Then a unit increase in
coordinate `k`, holding the other coordinates fixed, multiplies the hazard by `exp (β k)`; for
every `u` in `[a, a + s]`, `P {u < τ} = exp (-∫ v in a..u, (I v z + m v z))`; the conditional
disease probability `P {a ≤ τ ≤ a + s, disease = true}` equals
`∫ u in a..(a + s), I u z * exp (-∫ v in a..u, (I v z + m v z))`;
`Ibar = I₀ a * ∫ w, relativeRisk β w ∂F_a`; and `I₀ a = Ibar / ∫ w, relativeRisk β w ∂F_a`.

Finally, for every probability law `F` on covariate vectors under which `relativeRisk β` is
integrable and every `ε ≥ 0`, if `|∫ w, relativeRisk β w ∂F_a - ∫ w, relativeRisk β w ∂F| ≤ ε`
then `|Ibar - I₀ a * ∫ w, relativeRisk β w ∂F| ≤ I₀ a * ε`: replacing `F_a` by `F` costs at
most `I₀ a * ε`. In the
source this replacement is an approximation for relatively rare disease, fixed risk factors,
and modest disease and mortality effects. No quantitative threshold is supplied there, and
no exact age-invariance conclusion is asserted from those qualitative conditions.

## Sources

- N. Chatterjee, J. Shi and M. García-Closas, "Developing and evaluating polygenic risk prediction models for stratified disease prevention", Nature Reviews Genetics 17 (2016), 392–406, Box 1 and the absolute-risk estimation section, https://doi.org/10.1038/nrg.2016.27.
