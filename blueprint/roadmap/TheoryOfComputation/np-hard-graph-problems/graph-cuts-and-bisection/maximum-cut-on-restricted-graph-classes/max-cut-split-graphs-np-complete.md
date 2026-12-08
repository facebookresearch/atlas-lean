# MAXIMUM CUT ON SPLIT GRAPHS is NP-complete

The decision problem MAXIMUM CUT ON SPLIT GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MAX CUT on split graphs belongs to NP](max-cut-split-graphs-mem-np.md), and [SAT reduces to MAX CUT on split graphs](sat-dec-poly-many-one-red-max-cut-split.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MAXIMUM CUT ON SPLIT GRAPHS as a decision problem](max-cut-split-graphs-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MAX CUT on split graphs belongs to NP](max-cut-split-graphs-mem-np.md)
- [SAT reduces to MAX CUT on split graphs](sat-dec-poly-many-one-red-max-cut-split.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- H. L. Bodlaender and K. Jansen, "On the complexity of the maximum cut problem", Nordic Journal of Computing 7(1) (2000), 14-31 (conference version: STACS 94, LNCS 775 (1994), 769-780, doi:10.1007/3-540-57785-8_189).
