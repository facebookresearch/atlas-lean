# Liability Risk prs family History

Liability-threshold prediction from a polygenic score and family history. The population
law is the zero-mean five-coordinate Gaussian with covariance `familyCovariance`. The score
is scaled to have variance and covariance with target liability equal to `V`; calibration
uses the population case indicator. Score conditioning is an almost-everywhere identity.

For every observed-relative subset, the relative moments are normalized multivariate
truncated-Gaussian integrals, and the target moments obey Pearson–Aitken selection formulas.
The singleton refinement gives the upper- and lower-truncated normal moments explicitly.
Missing relatives are marginalized by projecting onto retained coordinates and taking the
corresponding covariance submatrix. Setting `a = b = c = h2` gives the matrix with rows
`(1, V, h2/2, h2/2, h2/2)`, `(V, V, V/2, V/2, V/2)`, `(h2/2, V/2, 1, 0, h2/2)`,
`(h2/2, V/2, 0, 1, h2/2)` and `(h2/2, V/2, h2/2, h2/2, 1)`.

The risk is the upper tail of the normal distribution matching the posterior moments;
normality of the exact posterior after threshold selection is not asserted. The offspring
threshold can be any covariate-dependent real value, or `Function.invFun normalCDF (1 - K)`,
the inverse-CDF threshold for `0 < K < 1`.

Positive semidefiniteness, positive score variance, invertibility of the observed-relative
conditioning block, positive history-event probability, and positive posterior variance for
the normal-tail formula make the conditioning and standardization well-defined.

## Sources

- M. L. A. Hujoel, P.-R. Loh, B. M. Neale and A. L. Price, "Incorporating family history of disease improves polygenic risk scores in diverse populations", Cell Genomics 2 (2022), 100152, STAR Methods, "PRS-FHliab", equations (3)–(5), DOI: 10.1016/j.xgen.2022.100152.
