# MAXIMUM CUT ON UNIT DISK GRAPHS is NP-complete

The decision problem MAXIMUM CUT ON UNIT DISK GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MAX CUT on unit disk graphs belongs to NP](max-cut-unit-disk-graphs-mem-np.md), and [SAT reduces to MAX CUT on unit disk graphs](sat-dec-poly-many-one-red-max-cut-unit-d.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MAXIMUM CUT ON UNIT DISK GRAPHS as a decision problem](max-cut-unit-disk-graphs-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MAX CUT on unit disk graphs belongs to NP](max-cut-unit-disk-graphs-mem-np.md)
- [SAT reduces to MAX CUT on unit disk graphs](sat-dec-poly-many-one-red-max-cut-unit-d.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. Díaz and M. Kamiński, "MAX-CUT and MAX-BISECTION are NP-hard on unit disk graphs", Theoretical Computer Science 377 (2007), 271-276, doi:10.1016/j.tcs.2007.02.013 (preprint arXiv:cs/0609128).
