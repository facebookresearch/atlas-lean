# COMPARABILITY GRAPH SANDWICH is NP-complete

The decision problem COMPARABILITY GRAPH SANDWICH belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [COMPARABILITY GRAPH SANDWICH belongs to NP](comparability-graph-sandwich-mem-np.md), and [SAT reduces to COMPARABILITY GRAPH SANDWICH](sat-dec-poly-many-one-red-comparability-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [COMPARABILITY GRAPH SANDWICH as a decision problem](comparability-graph-sandwich-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [COMPARABILITY GRAPH SANDWICH belongs to NP](comparability-graph-sandwich-mem-np.md)
- [SAT reduces to COMPARABILITY GRAPH SANDWICH](sat-dec-poly-many-one-red-comparability-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. C. Golumbic, H. Kaplan and R. Shamir, "Graph sandwich problems", Journal of Algorithms 19(3) (1995), 449-473, doi:10.1006/jagm.1995.1047.
