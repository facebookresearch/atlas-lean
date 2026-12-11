# PRS-PCA

Pruning and thresholding retain the source-GWAS estimate at each surviving
SNP and assign zero otherwise. Standardize each resulting PRS using its sample mean and
sample standard deviation (denominator `N - 1`), assumed positive, and choose a unit first
principal-component loading from that matrix alone. Its projection is an affine polygenic
score with SNP weights `∑ k, w k * β j k / σ k` and centering offset
`-∑ k, w k * μ k / σ k`.

The source estimates, clumping decisions, thresholds and target genotypes are fixed here;
only the target phenotype is random under the null law `ν`. Thus `choose` has no phenotype
argument, including for tie-breaking. Given a measurable, calibrated association test for
each fixed score, the single PRS-PC1 test controls type I error at the nominal level,
without a correction over the settings. This does not assert calibration for arbitrary tests.

Selecting the smallest setting p-value can inflate type I error: with more than one
independent uniform null p-value, its rejection probability at each level α with 0 < α < 1 is
`1 - (1 - α) ^ K > α`.
This is an exact instance of the selection problem, not an independence assumption on PRS
settings in general; identical settings need not cause strict inflation. Under a
permutation-invariant null phenotype law, exhaustive permutation calibration that repeats
the selection controls type I error, including dependent settings and ties.

## Sources

- B. J. Coombes, A. Ploner, S. E. Bergen et al., "A principal component approach to improve association testing with polygenic risk scores", Genetic Epidemiology 44 (2020), Methods, "Polygenic risk scores" and "PRS-PCA approach" (authors' preprint version), https://doi.org/10.1002/gepi.22339, PMCID PMC7722089. The imported `GenomicPrediction.PRSModel.accuracySq` retains its ratio-of-expectations meaning; this finite-sample PCA transformation introduces no new accuracy definition.
