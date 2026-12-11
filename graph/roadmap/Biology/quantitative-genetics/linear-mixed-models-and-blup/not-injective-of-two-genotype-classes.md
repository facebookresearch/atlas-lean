# Confounding of additive and dominance marker effects with two genotype classes

For uncentered allele counts `X` and heterozygosity indicators `Z`, if each marker has at
most two of the genotype classes `0`, `1`, `2`, each column of `Z` is affine in the
corresponding column of `X`. Thus `Z = X A + 1 cᵀ` with diagonal `A`, and every dominance
marker effect can be absorbed into additive marker effects and the intercept in `Q`.
Consequently, the map from fixed, additive and dominance coefficients to fitted genotype
means is not injective. The positive marker count ensures a nontrivial dominance coefficient
space; finitely many individuals and markers are represented by `Fin n` and `Fin m`.
This concerns marker coefficients in the DGBLUP marker formulation, not identifiability
of covariance parameters.

## Sources

- G. P. Ramstein, S. J. Larsson, J. P. Cook et al., "Dominance effects and functional enrichments improve prediction of agronomic traits in hybrid maize", Genetics 215(1) (2020), 215–230, https://doi.org/10.1534/genetics.120.303025.
