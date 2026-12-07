# CUBICAL GRAPH RECOGNITION is NP-complete

The decision problem CUBICAL GRAPH RECOGNITION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CUBICAL GRAPH RECOGNITION belongs to NP](cubical-graph-recognition-mem-np.md), and [SAT reduces to CUBICAL GRAPH RECOGNITION](sat-dec-poly-many-one-red-cubical-graph.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CUBICAL GRAPH RECOGNITION as a decision problem](cubical-graph-recognition-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CUBICAL GRAPH RECOGNITION belongs to NP](cubical-graph-recognition-mem-np.md)
- [SAT reduces to CUBICAL GRAPH RECOGNITION](sat-dec-poly-many-one-red-cubical-graph.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- F. Afrati, C. H. Papadimitriou and G. Papageorgiou, "The complexity of cubical graphs", Information and Control 66 (1985), 53-60, doi:10.1016/S0019-9958(85)80012-7.
