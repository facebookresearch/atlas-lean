# CREEK is NP-complete

The decision problem CREEK belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CREEK belongs to NP](creek-mem-np.md), and [SAT reduces to CREEK](sat-dec-poly-many-one-red-creek.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Creek Dec](creek-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CREEK belongs to NP](creek-mem-np.md)
- [SAT reduces to CREEK](sat-dec-poly-many-one-red-creek.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- A. Uejima and K. Oe, "The computational complexity of Creek puzzles on several grids", Journal of Information Processing 28 (2020), 911-918, doi:10.2197/ipsjjip.28.911, Theorem 1.
