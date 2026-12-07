# MINIMUM CUT LINEAR ARRANGEMENT on edge-weighted trees is NP-complete

The decision problem MINIMUM CUT LINEAR ARRANGEMENT on edge-weighted trees is NP-complete: it
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Monien and Sudborough (1988).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM CUT LINEAR ARRANGEMENT on edge-weighted trees belongs to NP](minimum-cut-linear-arrangement-weighted-4-2.md), and [SAT reduces to MINIMUM CUT LINEAR ARRANGEMENT on edge-weighted trees](sat-dec-poly-many-one-red-minimum-cut-li-7.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MINIMUM CUT LINEAR ARRANGEMENT on edge-weighted trees](minimum-cut-linear-arrangement-weighted-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM CUT LINEAR ARRANGEMENT on edge-weighted trees belongs to NP](minimum-cut-linear-arrangement-weighted-4-2.md)
- [SAT reduces to MINIMUM CUT LINEAR ARRANGEMENT on edge-weighted trees](sat-dec-poly-many-one-red-minimum-cut-li-7.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
