# INTERVAL GRAPH SANDWICH is NP-complete

The decision problem INTERVAL GRAPH SANDWICH belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INTERVAL GRAPH SANDWICH belongs to NP](part-03/interval-graph-sandwich-mem-np.md), and [SAT reduces to INTERVAL GRAPH SANDWICH](part-03/sat-dec-poly-many-one-red-interval-graph.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [INTERVAL GRAPH SANDWICH as a decision problem](interval-graph-sandwich-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INTERVAL GRAPH SANDWICH belongs to NP](part-03/interval-graph-sandwich-mem-np.md)
- [SAT reduces to INTERVAL GRAPH SANDWICH](part-03/sat-dec-poly-many-one-red-interval-graph.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. C. Golumbic and R. Shamir, "Complexity and algorithms for reasoning about time: a graph-theoretic approach", Journal of the ACM 40 (1993), 1108-1133, doi:10.1145/174147.169675 ("the interval graph sandwich problem is introduced, and is shown to be NP-complete").
- M. C. Golumbic, H. Kaplan, and R. Shamir, "On the complexity of DNA physical mapping", Advances in Applied Mathematics 15 (1994), 251-261, doi:10.1006/aama.1994.1009.
