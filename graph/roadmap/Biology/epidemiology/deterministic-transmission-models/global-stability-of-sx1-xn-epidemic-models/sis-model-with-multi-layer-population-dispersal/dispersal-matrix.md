# Dispersal Matrix

The dispersal matrix `L(x)`: block diagonal over classes; in the block of class `α`, the diagonal entry of patch `i` is `∑_{k ≠ i} move α k i * x (α, k) / x (α, i)` and the entry in row `i`, column `j ≠ i` is `-move α j i * x (α, j) / x (α, i)`.
