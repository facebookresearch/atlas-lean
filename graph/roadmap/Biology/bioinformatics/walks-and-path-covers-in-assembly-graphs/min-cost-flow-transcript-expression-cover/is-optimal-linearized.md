# Optimal point of the linearized program

For lower bounds `r`, capacities `c` and sizes
`w`, a pair `(x, y)` is optimal for the linearized program when it is feasible for it and
`linearObjective c w x y ≤ linearObjective c w x' y'` for every feasible pair `(x', y')`.

## Sources

- J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang, *BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol. 12(2) (2016) e1004772, Methods, Section 3, Step 4 (the 0–1 linear program).
