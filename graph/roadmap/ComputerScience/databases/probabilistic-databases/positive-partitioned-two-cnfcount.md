# Satisfying-assignment count for positive partitioned 2-CNF

Return the number of satisfying assignments of the encoded formula. The input is
`n₁` true bits, a false bit, `n₂` true bits, a false bit, and exactly `n₁ * n₂` adjacency
bits in row-major order. Entry `(i, j)` is true precisely when the clause `Xᵢ ∨ Yⱼ` occurs.
Assignments include all `n₁ + n₂` variables, including isolated vertices. Malformed inputs
have count zero.
