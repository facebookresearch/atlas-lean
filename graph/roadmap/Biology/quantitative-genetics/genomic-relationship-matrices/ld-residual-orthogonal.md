# Ld Residual orthogonal

Each least-squares LD residual is orthogonal to every linear combination of its selected
preceding markers. The genotype columns are standardized using divisor `N`, positions are
nondecreasing in base pairs, and the selected sets lie in the 100 kb genotyped or 500 kb imputed
window. Correlation pruning is represented by its required outcome: every selected Gram matrix
has invertible determinant. The number of individuals `N` is positive, and the sum of the
`N`-normalized empirical variances of the residuals (`totalResidualVariance X P`) is assumed
positive.

## Sources

- A. Gusev et al., "Quantifying missing heritability at known GWAS loci", PLoS Genetics 9 (2013), e1003993, Methods sections "Variance-components model" and "Transformation by linear regression (LD-residual)", https://doi.org/10.1371/journal.pgen.1003993.
