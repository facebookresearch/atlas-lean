# QUADRATIC CONGRUENCES is NP-complete

The decision problem [QUADRATIC CONGRUENCES](quadratic-congruences-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [QUADRATIC CONGRUENCES belongs to NP](quadratic-congruences-mem-np.md), and [SAT reduces to QUADRATIC CONGRUENCES](sat-dec-poly-many-one-red-quadratic-cong-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Quadratic Congruences Dec](quadratic-congruences-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [QUADRATIC CONGRUENCES belongs to NP](quadratic-congruences-mem-np.md)
- [SAT reduces to QUADRATIC CONGRUENCES](sat-dec-poly-many-one-red-quadratic-cong-2.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [AN1] QUADRATIC CONGRUENCES.
- K. L. Manders and L. M. Adleman, "NP-complete decision problems for binary quadratics", Journal of Computer and System Sciences 16 (1978), 168-184, doi:10.1016/0022-0000(78)90044-2.
