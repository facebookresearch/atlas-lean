# Objective of a map from items to bins

For capacities `c`, sizes `w` and a map
`f : Fin n → Fin m`, the packing objective of the matrix of `f` is the sum over bins `i` of
`(c i - ∑ j ∈ {j | f j = i}, w j) ^ 2`, the squared difference between the capacity of bin `i`
and the total size of the items packed into it.

## Sources

- J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang, *BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol. 12(2) (2016) e1004772, Methods, Section 3, Steps 2 and 3, Equation (1) (a bin may hold items of total size smaller or larger than its capacity).
