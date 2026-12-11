# Age-period-cohort model of a hazard rate on a Lexis diagram

The parameters of the model
`log λ(a, p) = μ + α(a) + π(p) + γ(p - a)` of a hazard rate `λ` in age group `a` and calendar
period `p`: an intercept `μ`, age effects `α a`, period effects `π p` and cohort effects `γ c`,
where the birth cohort `c = p - a` is an integer. The age, period and cohort effects are arbitrary
functions; they are the model's deviation terms from its intercept.

## Sources

- P. S. Rosenberg, A. Miranda-Filho and D. C. Whiteman, Comparative age-period-cohort analysis, BMC Med. Res. Methodol. 23 (2023) 238, which fits an extended version of Holford's classic age-period-cohort model (Introduction) to the hazard rates of each stratum on a Lexis diagram, the cohort of a cell being `c* = p* - a*` (Methods, section "A fundamental theorem for comparative age-period-cohort analysis"). The model has an intercept `μ^(g)` (section "PH-A: Absolute proportionality"), trend parameters and age, period and cohort deviations (Table 1, rows B to E). The source decomposes the fitted rates into products of its estimable functions and exponentials of the period or cohort deviations (section "PH-L: Longitudinal in age"; Table 1, row A) and compares the estimable functions on the log scale (Table 1, rows G to J and footnote c), but does not write the model out. Taking the age, period and cohort effects as arbitrary functions that absorb the trend parameters is this formalization's encoding.
