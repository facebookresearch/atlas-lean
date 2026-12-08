# TREEWIDTH ON LOCALLY CONNECTED GRAPHS is NP-complete

The decision problem TREEWIDTH ON LOCALLY CONNECTED GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TREEWIDTH on locally connected graphs belongs to NP](treewidth-locally-connected-mem-np.md), and [SAT reduces to TREEWIDTH on locally connected graphs](sat-dec-poly-many-one-red-treewidth-loca.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TREEWIDTH ON LOCALLY CONNECTED GRAPHS as a decision problem](treewidth-locally-connected-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TREEWIDTH on locally connected graphs belongs to NP](treewidth-locally-connected-mem-np.md)
- [SAT reduces to TREEWIDTH on locally connected graphs](sat-dec-poly-many-one-red-treewidth-loca.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- S. Arnborg, D. G. Corneil and A. Proskurowski, "Complexity of finding embeddings in a k-tree", SIAM Journal on Algebraic and Discrete Methods 8 (1987), 277-284, doi:10.1137/0608024 (NP-completeness of TREEWIDTH on all graphs, the source problem of the reduction).
- ISGCI, *Information System on Graph Classes and their Inclusions*, class "locally connected" (gc_932, https://www.graphclasses.org/classes/gc_932.html), problem treewidth decomposition: NP-complete, reference [1506] (a note: adding a universal vertex to a connected graph gives a locally connected graph; "Treewidth is reduced analogously to clique (Communicated by Arne Leitert)").
