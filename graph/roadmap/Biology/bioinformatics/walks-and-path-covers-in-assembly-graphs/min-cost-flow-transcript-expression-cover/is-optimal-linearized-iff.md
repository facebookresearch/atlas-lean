# The linearized program is equivalent to the quadratic program

For lower bounds `r`,
capacities `c` and sizes `w`, a pair `(x, y)` is optimal for the linearized program if and only
if `x` is an optimal packing assignment and `y i j k = x i j * x i k` for every bin `i` and all
items `j ≤ k`.

## Sources

- J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang, *BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol. 12(2) (2016) e1004772, Methods, Section 3, Step 4 (the 0–1 quadratic program is equivalently transformed into a 0–1 linear program).
