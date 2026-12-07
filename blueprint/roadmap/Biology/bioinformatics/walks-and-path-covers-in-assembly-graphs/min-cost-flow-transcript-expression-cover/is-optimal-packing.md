# Optimal packing assignment

For lower bounds `r`, capacities `c` and sizes `w`, a matrix
`x` is an optimal packing assignment when it is a feasible packing assignment for `r` and
`packingObjective c w x ≤ packingObjective c w x'` for every feasible packing assignment `x'`
for `r`.

## Sources

- J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang, *BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol. 12(2) (2016) e1004772, Methods, Section 3, Step 3, Equations (1) and (2) (`min f`).
