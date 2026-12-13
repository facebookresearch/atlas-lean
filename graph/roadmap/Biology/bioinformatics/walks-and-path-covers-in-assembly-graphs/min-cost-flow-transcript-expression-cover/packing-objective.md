# Squared-mismatch packing objective

For bin capacities `c : Fin m → ℝ`, item sizes
`w : Fin n → ℝ` and an assignment matrix `x : Fin m → Fin n → ℝ`, the value
`∑ i, (c i - ∑ j, w j * x i j) ^ 2`.

## Sources

- J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang, *BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol. 12(2) (2016) e1004772, Methods, Section 3, Step 3, Equations (1) and (2) (objective `f`).
