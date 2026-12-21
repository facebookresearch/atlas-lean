# Genetic-value term equals the heritability for standardized genotypes

Let `(h², β, ε)` be an [LD-score model](../../ld-score-regression-and-summary-statistics/ld-score-regression/model.md) on a measure `μ` with
`N ≠ 0` individuals and `M ≠ 0` markers, and let `X` be a
[standardized](../../ld-score-regression-and-summary-statistics/ld-score-regression/is-standardized.md) real `N × M` genotype matrix with
[in-sample LD matrix](ld-matrix.md) `R`. With target LD matrix `S = R`, the
[training integral of the target cross moment](quad-cov.md) of the effects with themselves is
`C_R(β, β) = h²`.
