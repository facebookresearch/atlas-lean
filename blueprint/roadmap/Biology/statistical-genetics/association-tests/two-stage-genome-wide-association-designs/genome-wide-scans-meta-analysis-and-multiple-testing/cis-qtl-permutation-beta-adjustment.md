# Cis QTL permutation beta adjustment

Cis-QTL permutation adjustment and the beta approximation of permutation minima. Phenotype-only
permutations preserve the fixed genotypes and hence their LD. Ties are extreme (Ongen et al.,
Sections 2.3–2.4, count only null correlations stronger than the observed one); negating the minimum
matches the prerequisite statistic's upper-tail convention. The direct adjustment has the Monte
Carlo floor, and the adaptive adjustment uses the first prefix reaching its extreme-outcome
threshold or permutation budget.

For a nonempty jointly independent family of uniform nominal p-values, the minimum has law
`Beta(1, L)` and CDF `1 - (1 - p)^L` on `[0, 1]`. At the supplied fitted pair (positive shapes, a
global maximiser) and interior observations, the displayed beta log-likelihood equals the sum of log
densities. A fitted pair is supplied together with positivity and global maximality, so existence of
an MLE is not asserted. Its reported adjustment is the lower tail, which can be arbitrarily far
below the Monte Carlo floor. Calibration is exact under the additional hypothesis that the minimum
has that beta law.

Ongen et al. (Section 3) read the fitted second shape as an effective test count; a first shape near
one, a smaller effective count under LD, and calibration with hundreds to a thousand permutations
are empirical descriptions, without universal parameter bounds or a guarantee for an estimated law.
Per-phenotype adjusted values may be supplied to a genome-wide FDR procedure such as
Storey–Tibshirani; no FDR guarantee is inferred from the fitting step alone.

## Sources

- H. Ongen, A. Buil, A. A. Brown et al., "Fast and efficient QTL mapper for thousands of molecular phenotypes", Bioinformatics 32(10) (2016), 1479–1485 (published online 26 December 2015), Sections 2.2–2.6 (Equations 1–5) and 3, https://doi.org/10.1093/bioinformatics/btv722.
