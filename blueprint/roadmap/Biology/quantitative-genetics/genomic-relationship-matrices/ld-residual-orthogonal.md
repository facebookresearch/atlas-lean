# Ld Residual orthogonal

Each least-squares LD residual is orthogonal to every linear combination of its selected
preceding markers. The genotype columns are standardized using divisor `N`, positions are
nondecreasing in base pairs, and the selected sets lie in the 100 kb genotyped or 500 kb imputed
window. Correlation pruning is represented by its required outcome: every selected Gram matrix
has invertible determinant. The residual GRM uses the sum of `N`-normalized empirical residual
variances, assumed positive; the same construction applies to genome-wide or locus-specific
marker lists.

The REML heritability procedure is methodological context: in `y = Zγ + g + e`, the genetic and
environmental covariances are `σ²_g • ldResidualGRM X P` and `σ²_e • 1`, with their sum given by
`ldResidualCov`. For nonnegative variance components with positive sum, the heritability ratio
is `σ²_g / (σ²_g + σ²_e)`.

## Sources

- A. Gusev et al., "Quantifying missing heritability at known GWAS loci", PLoS Genetics 9 (2013), e1003993, Methods sections "Variance-components model" and "Transformation by linear regression (LD-residual)", https://doi.org/10.1371/journal.pgen.1003993.
