# EPT GRAPH RECOGNITION is NP-complete

The decision problem EPT GRAPH RECOGNITION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EPT GRAPH RECOGNITION belongs to NP](ept-graph-recognition-mem-np.md), and [SAT reduces to EPT GRAPH RECOGNITION](sat-dec-poly-many-one-red-ept-graph-reco.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [EPT GRAPH RECOGNITION as a decision problem](ept-graph-recognition-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EPT GRAPH RECOGNITION belongs to NP](ept-graph-recognition-mem-np.md)
- [SAT reduces to EPT GRAPH RECOGNITION](sat-dec-poly-many-one-red-ept-graph-reco.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. C. Golumbic and R. E. Jamison, "Edge and vertex intersection of paths in a tree", Discrete Mathematics 55 (1985), 151-159, doi:10.1016/0012-365X(85)90043-3.
- A. Boyacı, T. Ekim, M. Shalom and S. Zaks, "Graphs of edge-intersecting non-splitting paths in a tree: representations of holes, Part I", arXiv:1309.2898, Section 1.2 ("it is shown that EPT graph recognition is NP-complete", citing Golumbic and Jamison, Discrete Mathematics 55).
- L. Alcón, M. Gutierrez and M. P. Mazzoleni, "Helly EPT graphs on bounded degree trees: forbidden induced subgraphs and efficient recognition", arXiv:1604.08775, Section 2 (the definition of an EPT representation).
