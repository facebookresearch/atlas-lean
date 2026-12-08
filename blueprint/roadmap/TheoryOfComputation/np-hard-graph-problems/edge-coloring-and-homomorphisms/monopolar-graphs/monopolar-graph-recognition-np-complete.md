# MONOPOLAR GRAPH RECOGNITION is NP-complete

The decision problem MONOPOLAR GRAPH RECOGNITION is NP-complete: it belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Source: Farrugia (2004), Theorem 2; ISGCI, class `gc_1272`.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MONOPOLAR GRAPH RECOGNITION belongs to NP](monopolar-graph-recognition-mem-np.md), and [SAT reduces to MONOPOLAR GRAPH RECOGNITION](sat-dec-poly-many-one-red-monopolar-grap.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MONOPOLAR GRAPH RECOGNITION](monopolar-graph-recognition-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MONOPOLAR GRAPH RECOGNITION belongs to NP](monopolar-graph-recognition-mem-np.md)
- [SAT reduces to MONOPOLAR GRAPH RECOGNITION](sat-dec-poly-many-one-red-monopolar-grap.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
