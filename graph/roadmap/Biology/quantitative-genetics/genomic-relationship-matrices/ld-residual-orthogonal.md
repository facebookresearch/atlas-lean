# Ld Residual orthogonal

For any natural numbers `N, M`, any real matrix `X : Matrix (Fin N) (Fin M) ℝ`, and any family of
selected column sets `P : Fin M → Finset (Fin M)` such that each selected Gram matrix
`(predecessorMatrix X P j)ᵀ * predecessorMatrix X P j` has invertible determinant, each
least-squares LD residual is orthogonal to every linear combination of its selected columns `P j`.
Neither standardization, positional ordering, a physical window, `N > 0`, nor positive total
residual variance is assumed.

## Sources

- A. Gusev et al., "Quantifying missing heritability at known GWAS loci", PLoS Genetics 9 (2013), e1003993, Methods sections "Variance-components model" and "Transformation by linear regression (LD-residual)", https://doi.org/10.1371/journal.pgen.1003993.
