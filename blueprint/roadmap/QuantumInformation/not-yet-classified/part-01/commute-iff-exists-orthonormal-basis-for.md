# Simultaneous diagonalization theorem

**Simultaneous diagonalization theorem** (Nielsen & Chuang, *Quantum Computation and Quantum
Information*, Theorem 2.2). Two symmetric operators `A` and `B` on a finite-dimensional inner
product space commute if and only if there is an orthonormal basis of common eigenvectors — an
orthonormal basis with respect to which both `A` and `B` are diagonal. (Over `𝕜 = ℂ`, `IsSymmetric`
is Hermiticity, recovering the textbook statement.)

## Sources

- Nielsen and Chuang, *Quantum Computation and Quantum Information*, Theorem 2.2; formalized by Axiomatic AI as `LinearMap.IsSymmetric.commute_iff_exists_orthonormalBasis_forall_apply_eq_smul` in `AxQM/ToMathlib/Analysis/InnerProductSpace/JointEigenspace.lean` (Axiomatic-AI/AxQM, branch `independent`, 2ccf167; difficulty band small).
