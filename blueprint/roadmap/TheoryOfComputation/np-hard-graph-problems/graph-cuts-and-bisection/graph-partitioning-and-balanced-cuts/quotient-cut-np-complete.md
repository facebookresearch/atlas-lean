# QUOTIENT CUT is NP-complete

The decision problem QUOTIENT CUT belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [QUOTIENT CUT belongs to NP](quotient-cut-mem-np.md), and [SAT reduces to QUOTIENT CUT](sat-dec-poly-many-one-red-quotient-cut.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [QUOTIENT CUT as a decision problem](quotient-cut-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [QUOTIENT CUT belongs to NP](quotient-cut-mem-np.md)
- [SAT reduces to QUOTIENT CUT](sat-dec-poly-many-one-red-quotient-cut.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, MINIMUM QUOTIENT CUT.
- J. K. Park and C. A. Phillips, "Finding minimum-quotient cuts in planar graphs", Proceedings of the 25th Annual ACM Symposium on Theory of Computing (STOC 1993), 766-775, doi:10.1145/167088.167284.
