# Feasible assignments are maps from items to bins

For lower bounds `r : Fin m → ℕ`, a
matrix `x` is a feasible packing assignment if and only if `x` is the matrix of some map
`f : Fin n → Fin m` that sends at least `r i` items to each bin `i`.

## Sources

- J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang, *BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol. 12(2) (2016) e1004772, Methods, Section 3, Step 3 (each item goes into one and only one bin; the lower bounds of Equations (1) and (2)).
