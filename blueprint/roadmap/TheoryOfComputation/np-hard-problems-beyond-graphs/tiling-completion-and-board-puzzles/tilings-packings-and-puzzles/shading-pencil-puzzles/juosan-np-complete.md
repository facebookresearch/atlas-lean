# JUOSAN is NP-complete

The decision problem JUOSAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [JUOSAN belongs to NP](juosan-mem-np.md), and [SAT reduces to JUOSAN](sat-dec-poly-many-one-red-juosan.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Juosan Dec](juosan-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [JUOSAN belongs to NP](juosan-mem-np.md)
- [SAT reduces to JUOSAN](sat-dec-poly-many-one-red-juosan.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- C. Iwamoto and T. Ibusuki, "Polynomial-time reductions from 3SAT to Kurotto and Juosan puzzles", IEICE Transactions on Information and Systems E103-D(3) (2020), 500-505, doi:10.1587/transinf.2019FCP0004 (Section 1: the rules and the decision problem; Theorem 1).
