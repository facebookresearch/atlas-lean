# Feasible packing assignment

For lower bounds `r : Fin m → ℕ`, a matrix
`x : Fin m → Fin n → ℝ` is a feasible packing assignment when every entry is `0` or `1`, every
column sums to `1` (`∑ i, x i j = 1` for each item `j`), and every row `i` sums to at least
`r i` (`r i ≤ ∑ j, x i j`). With `r i = 1` for all `i` these are the constraints of the source's
Equation (1); with `r i` the number of items previously packed into bin `i` they are those of
Equation (2).

## Sources

- J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang, *BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol. 12(2) (2016) e1004772, Methods, Section 3, Step 3, Equations (1) and (2) (constraints).
