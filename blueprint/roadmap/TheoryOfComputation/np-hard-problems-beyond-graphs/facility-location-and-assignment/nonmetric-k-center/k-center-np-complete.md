# k-CENTER (GENERALIZED, NONMETRIC) is NP-complete

The decision problem of generalized
nonmetric k-center on bitstrings is NP-complete: it belongs to NP, and every decision problem in
NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [k-CENTER (GENERALIZED, NONMETRIC) belongs to NP](k-center-mem-np.md), and [SAT reduces to k-CENTER (GENERALIZED, NONMETRIC)](sat-dec-poly-many-one-red-k-center.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Generalized nonmetric k-center as a decision problem](k-center-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [k-CENTER (GENERALIZED, NONMETRIC) belongs to NP](k-center-mem-np.md)
- [SAT reduces to k-CENTER (GENERALIZED, NONMETRIC)](sat-dec-poly-many-one-red-k-center.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Oded Kariv and S. Louis Hakimi, "An algorithmic approach to network location problems. I: The p-centers", SIAM Journal on Applied Mathematics 37 (1979), 513-538.
