# Shrinkage matrix for the marginal scores

For natural numbers `N`, `M`, a real number `h²` and a real `N × M` genotype matrix `X` with
[in-sample LD matrix](ld-matrix.md) `R`, the shrinkage matrix is the real `M × M` matrix

`K = (h² / M) R V⁻¹`,

where `V` is the [second-moment matrix of the marginal scores](score-cov.md), with the convention
that the inverse of a singular matrix is the zero matrix: `K = 0` when `V` is singular.
