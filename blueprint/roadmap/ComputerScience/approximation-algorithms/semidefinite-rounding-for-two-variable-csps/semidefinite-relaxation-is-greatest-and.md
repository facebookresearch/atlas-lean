# Semidefinite relaxation is Greatest and upper bound

The semidefinite relaxation of weighted MAX-2SAT: the signed-pair objective exactly
encodes satisfied weight when signs are in `{−1, 1}` and truth means agreement with the
reference; replacing products by inner products of unit vectors in `ℝ^(n+1)` gives an
attained optimum upper-bounding the maximum satisfied weight. `EpsilonOptimal` records
unit feasibility and objective at least this optimum minus ε.

Weights are nonnegative and indexed by clause occurrence. `WellFormed F` supplies the
finite variable bounds and clause lengths at most two. Empty clauses score zero; repeated
literals and repeated clauses retain the repository's list semantics. Unary scores use
`(1 ± Y₀ᵢ)/2`; binary scores use half of each such reference term and one
`(1 ± Yᵢⱼ)/4`, so all coefficients are nonnegative. The decision threshold in `F` does
not affect this optimization objective.

## Sources

- M. X. Goemans and D. P. Williamson, "Improved Approximation Algorithms for Maximum Cut and Satisfiability Problems Using Semidefinite Programming", Journal of the ACM 42(6) (1995), 1115–1145, §7.2.1, pp. 1133–1135, programs (Q′), (SAT), and (P′).
