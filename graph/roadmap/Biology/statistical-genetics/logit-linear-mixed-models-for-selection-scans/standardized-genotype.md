# Standardized genotype matrix

For genotypes `G_ik` of `N` individuals at `M` SNPs and
allele frequencies `f_k`, `X_ik = (G_ik - 2 f_k) / √(2 f_k (1 - f_k))`. When
`2 f_k (1 - f_k) ≤ 0` the square root is `0` and the column is `0` (`x / 0 = 0`).

## Sources

- J. Yang, B. Benyamin, B. P. McEvoy et al., "Common SNPs explain a large proportion of the heritability for human height", Nat. Genet. 42 (2010), 565–569 (standardized genotypes of the GRM).
