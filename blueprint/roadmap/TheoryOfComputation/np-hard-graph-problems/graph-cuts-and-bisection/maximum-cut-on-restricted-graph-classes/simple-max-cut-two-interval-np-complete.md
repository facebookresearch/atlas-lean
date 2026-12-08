# MAXIMUM CUT ON 2-INTERVAL GRAPHS is NP-complete

The decision problem MAXIMUM CUT ON 2-INTERVAL GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SIMPLE MAX CUT on 2-interval graphs belongs to NP](simple-max-cut-two-interval-mem-np.md), and [SAT reduces to SIMPLE MAX CUT on 2-interval graphs](sat-dec-poly-many-one-red-simple-max-cut-14.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MAXIMUM CUT ON 2-INTERVAL GRAPHS as a decision problem](simple-max-cut-two-interval-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SIMPLE MAX CUT on 2-interval graphs belongs to NP](simple-max-cut-two-interval-mem-np.md)
- [SAT reduces to SIMPLE MAX CUT on 2-interval graphs](sat-dec-poly-many-one-red-simple-max-cut-14.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- R. Adhikary, K. Bose, S. Mukherjee and B. Roy, "Complexity of maximum cut on interval graphs", Discrete & Computational Geometry 70 (2023), 307-322, doi:10.1007/s00454-022-00472-y, Theorem 1 (MAX CUT is NP-complete on interval graphs).
- H. L. Bodlaender and K. Jansen, "On the complexity of the maximum cut problem", Nordic Journal of Computing 7 (2000), 14-31 (the reference ISGCI gives for this class).
- ISGCI, class "2-interval" (gc_40), problem Maximum cut, NP-complete.
