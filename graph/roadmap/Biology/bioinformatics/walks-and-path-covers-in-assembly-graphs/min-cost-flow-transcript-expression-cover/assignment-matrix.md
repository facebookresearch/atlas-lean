# Matrix of a map from items to bins

For `f : Fin n → Fin m`, the matrix with entry `1`
at `(i, j)` when `f j = i` and `0` otherwise.

## Sources

- J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang, *BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol. 12(2) (2016) e1004772, Methods, Section 3, Step 3 (`x_ij = 1` if item `j` is packed into bin `i`, `0` otherwise).
