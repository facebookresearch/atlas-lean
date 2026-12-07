# PARTITIONED GRAPH ISOMORPHISM is NP-complete

The decision problem PARTITIONED GRAPH ISOMORPHISM belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARTITIONED GRAPH ISOMORPHISM belongs to NP](partitioned-graph-isomorphism-mem-np.md), and [SAT reduces to PARTITIONED GRAPH ISOMORPHISM](sat-dec-poly-many-one-red-partitioned-gr.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PARTITIONED GRAPH ISOMORPHISM as a decision problem](partitioned-graph-isomorphism-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARTITIONED GRAPH ISOMORPHISM belongs to NP](partitioned-graph-isomorphism-mem-np.md)
- [SAT reduces to PARTITIONED GRAPH ISOMORPHISM](sat-dec-poly-many-one-red-partitioned-gr.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide" (fourth edition), Journal of Algorithms 3 (1982), 288-300, doi:10.1016/0196-6774(82)90026-8, problem [2] PARTITIONED GRAPH ISOMORPHISM (reference: F. Yao; transformation from EXACT COVER BY 3-SETS).
- F. F. Yao, "Graph 2-isomorphism is NP-complete", Information Processing Letters 9 (1979), 68-72, doi:10.1016/0020-0190(79)90130-3.
