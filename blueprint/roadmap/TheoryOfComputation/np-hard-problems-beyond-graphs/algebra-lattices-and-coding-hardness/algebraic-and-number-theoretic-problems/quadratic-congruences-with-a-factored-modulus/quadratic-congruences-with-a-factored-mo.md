# QUADRATIC CONGRUENCES with a factored modulus is NP-complete

The decision problem [QUADRATIC CONGRUENCES with a factored modulus](quadratic-congruences-factored-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [QUADRATIC CONGRUENCES with a factored modulus belongs to NP](quadratic-congruences-factored-mem-np.md), and [SAT reduces to QUADRATIC CONGRUENCES with a factored modulus](sat-dec-poly-many-one-red-quadratic-cong.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Quadratic Congruences Factored Dec](quadratic-congruences-factored-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [QUADRATIC CONGRUENCES with a factored modulus belongs to NP](quadratic-congruences-factored-mem-np.md)
- [SAT reduces to QUADRATIC CONGRUENCES with a factored modulus](sat-dec-poly-many-one-red-quadratic-cong.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [AN1] QUADRATIC CONGRUENCES, p. 249 (comment: "Remains NP-complete even if the instance includes a prime factorization of b and solutions to the congruence modulo all prime powers occurring in the factorization.").
- K. L. Manders and L. M. Adleman, "NP-complete decision problems for binary quadratics", Journal of Computer and System Sciences 16 (1978), 168-184, doi:10.1016/0022-0000(78)90044-2, Theorem 2 and the remark after it.
