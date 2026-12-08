# Consistency of the simple median estimator with a majority of valid instruments

With
`J ≥ 1` fixed and sample size `N → ∞` (Bowden, Davey Smith, Haycock and Burgess 2016),
if strictly more than `J / 2` variants are valid instruments, in the sense that their ratio
estimates converge in probability to the true causal effect `β`, then the simple median of the
`J` ratio estimates converges in probability to `β`, assuming only that every gene–exposure
estimate, invalid variants included, is almost surely nonzero.

Well-definedness, stated separately from the convergence hypothesis below: every gene–exposure
estimate `bX N j` is almost surely nonzero, for every sample size `N` and every variant `j`, so
each single-SNP ratio is a genuine ratio rather than the value `0` given by the convention
`x / 0 = 0`. This reflects the source's ratio-estimate convention and instrument-relevance
condition.

## Sources

- J. Bowden, G. Davey Smith, P. C. Haycock, and S. Burgess, "Consistent Estimation in Mendelian Randomization with Some Invalid Instruments Using a Weighted Median Estimator", Genetic Epidemiology 40 (2016), 304–314, https://doi.org/10.1002/gepi.21965 (PMC4849733).
