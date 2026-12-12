# Linearized packing objective

For capacities `c`, sizes `w`, an assignment matrix `x`
and product variables `y : Fin m → Fin n → Fin n → ℝ`, the value
`∑ i, (c i ^ 2 - 2 * c i * ∑ j, w j * x i j + ∑ j, ∑ k, w j * w k * y i (min j k) (max j k))`:
the expansion of `∑ i, (c i - ∑ j, w j * x i j) ^ 2` with each product `x i j * x i k` replaced
by `y i (min j k) (max j k)`. At feasible points of the linearized program it equals
`packingObjective c w x` (`IsLinearizedAssignment.linearObjective_eq`).

## Sources

- J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang, *BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol. 12(2) (2016) e1004772, Methods, Section 3, Step 4 (a new variable for each quadratic term of the objective).
