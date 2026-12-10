# Quantile credible intervals for the ancestor's birth age

For positive prior shapes
`a, b`, counts `nj ≤ nk` and `tk > 0`, write `Q` for the quantile function `cdfQuantile` of the
posterior ratio law `Beta(a + nj, b + nk - nj)`. For levels `0 < p ≤ q < 1`, the posterior law
of the birth age gives `[tk Q(p), tk Q(q)]` mass `q - p`, and the posterior law of the elapsed
time `tk - tj` gives `[tk (1 - Q(q)), tk (1 - Q(p))]` mass `q - p`.

## Sources

- S. I. Labidi-Galy et al., “High grade serous ovarian carcinomas originate in the fallopian tube”, Nature Communications 8 (2017), 1093, Results, “Evolutionary timeline of ovarian cancer development”, and Methods, “Estimating an evolutionary timeline”, https://doi.org/10.1038/s41467-017-00962-1, construct highest-posterior-density intervals from this posterior; S. Jones et al., “Comparative lesion sequencing provides insights into tumor evolution”, PNAS 105 (2008), 4283–4288, https://doi.org/10.1073/pnas.0712345105. The sources do not prove the masses of quantile intervals.
