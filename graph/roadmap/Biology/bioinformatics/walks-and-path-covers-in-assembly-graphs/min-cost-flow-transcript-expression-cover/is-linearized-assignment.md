# Feasible point of the linearized program

For lower bounds `r`, a pair `(x, y)` is
feasible for the linearized program when `x` is a feasible packing assignment for `r` and, for
every bin `i` and items `j ≤ k`, the entry `y i j k` is `0` or `1` and satisfies
`y i j k ≤ x i j`, `y i j k ≤ x i k` and `x i j + x i k - 1 ≤ y i j k`. The entries with
`j > k` are not constrained.

## Sources

- J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang, *BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol. 12(2) (2016) e1004772, Methods, Section 3, Step 4 (constraints on the new variables for `1 ≤ j ≤ k ≤ n`).
