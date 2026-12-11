# LT-FH association statistic and reduction to case-control GWAS

For the first `N` genotyped individuals, use their posterior mean genetic liabilities as a
continuous phenotype and compare `N r²` with a chi-square reference law with one degree of
freedom. The reference tail is a calibration choice, not an exact finite-sample null law.
The stated asymptotic calibration assumes i.i.d. pairs, independence under the null,
square integrability, and positive population variances. Related individuals and adjusted
analyses require their own calibration.

For a nonempty sample with positive genotype and phenotype variances, the statistic is the
Gaussian regression score test with a fitted intercept and the variance estimated under
the null using divisor `N`. It generalizes the Cochran–Armitage trend test by allowing a
continuous phenotype. Squared correlation is unchanged by any affine phenotype map with
nonzero slope. For `0 < h2 < 1`, with only the offspring's case status observed in the existing
family liability model, the posterior table is `a + b z`, where `z` is the case indicator,
`K = prevalence t`, `a = -h2 φ(t) / (1 - K)` and
`b = h2 φ(t) (1 / K + 1 / (1 - K)) > 0`. Consequently LT-FH equals the existing
Cochran–Armitage statistic. Finite identities use the existing zero-variance convention.
Covariates such as principal components, or BOLT-LMM applied to the posterior phenotype,
are optional extensions of this unadjusted statistic.

## Sources

- M. L. A. Hujoel, S. Gazal, P.-R. Loh, N. Patterson and A. L. Price, “Liability threshold modeling of case-control status and family history of disease increases association power”, Nature Genetics 52 (2020), 541–547, Results (“Overview of methods”, “Simulations”) and Methods (“LT-FH association statistic”), https://doi.org/10.1038/s41588-020-0613-6.
