# Doubly Standardized

A `p × n` gene-by-experiment expression matrix is doubly standardized when every
row (gene) has mean `0` and variance `1` with divisor `n`, and every column
(experiment) has mean `0` and variance `1` with divisor `p`: both `X` and `Xᵀ` are
standardized (`IsStandardized`). The variance conditions are unfolded:
`(1 / p) * ∑ i, (X i j) ^ 2 = 1` is stated as `∑ i, (X i j) ^ 2 = p`, and likewise for
rows.
