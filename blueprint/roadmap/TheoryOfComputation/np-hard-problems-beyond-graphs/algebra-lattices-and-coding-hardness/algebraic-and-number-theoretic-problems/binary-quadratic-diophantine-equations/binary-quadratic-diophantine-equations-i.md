# BINARY QUADRATIC DIOPHANTINE EQUATIONS is NP-complete

The decision problem [BINARY QUADRATIC DIOPHANTINE EQUATIONS](binary-quadratic-diophantine-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BINARY QUADRATIC DIOPHANTINE EQUATIONS belongs to NP](binary-quadratic-diophantine-mem-np.md), and [SAT reduces to BINARY QUADRATIC DIOPHANTINE EQUATIONS](sat-dec-poly-many-one-red-binary-quadrat.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Binary Quadratic Diophantine Dec](binary-quadratic-diophantine-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BINARY QUADRATIC DIOPHANTINE EQUATIONS belongs to NP](binary-quadratic-diophantine-mem-np.md)
- [SAT reduces to BINARY QUADRATIC DIOPHANTINE EQUATIONS](sat-dec-poly-many-one-red-binary-quadrat.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. C. Lagarias, "Succinct certificates for the solvability of binary quadratic Diophantine equations", Proceedings of the 20th Annual Symposium on Foundations of Computer Science (FOCS 1979), 47-54, doi:10.1109/SFCS.1979.40 (full version arXiv:math/0611209, Theorem 1.2(ii): the set of `a, b, c, d, e, f ∈ ℤ` such that `a x₁² + b x₁ x₂ + c x₂² + d x₁ + e x₂ + f = 0` has a solution in nonnegative integers is in NP, and with Manders and Adleman's result "testing membership in the sets Σ₁ and Σ₂ in Theorem 1.2 are both NP-complete").
- K. L. Manders and L. Adleman, "NP-complete decision problems for binary quadratics", Journal of Computer and System Sciences 16 (1978), 168-184, doi:10.1016/0022-0000(78)90044-2 (the special form `α x² + β y - γ = 0` with natural-number solutions is NP-complete).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [AN8] QUADRATIC DIOPHANTINE EQUATIONS (the special form).
