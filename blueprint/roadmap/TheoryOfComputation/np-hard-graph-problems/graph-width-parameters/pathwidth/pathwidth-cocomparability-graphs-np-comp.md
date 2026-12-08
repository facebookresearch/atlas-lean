# PATHWIDTH ON COCOMPARABILITY GRAPHS is NP-complete

The decision problem PATHWIDTH ON COCOMPARABILITY GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PATHWIDTH OF COCOMPARABILITY GRAPHS belongs to NP](pathwidth-cocomparability-graphs-mem-np.md), and [SAT reduces to PATHWIDTH OF COCOMPARABILITY GRAPHS](sat-dec-poly-many-one-red-pathwidth-coco.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PATHWIDTH ON COCOMPARABILITY GRAPHS as a decision problem](pathwidth-cocomparability-graphs-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PATHWIDTH OF COCOMPARABILITY GRAPHS belongs to NP](pathwidth-cocomparability-graphs-mem-np.md)
- [SAT reduces to PATHWIDTH OF COCOMPARABILITY GRAPHS](sat-dec-poly-many-one-red-pathwidth-coco.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. Habib and R. H. Möhring, "Treewidth of cocomparability graphs and a new order-theoretic parameter", Order 11 (1994), 47-60, doi:10.1007/BF01462229 (treewidth and pathwidth coincide on cocomparability graphs).
- S. Arnborg, D. G. Corneil, and A. Proskurowski, "Complexity of finding embeddings in a k-tree", SIAM Journal on Algebraic and Discrete Methods 8 (1987), 277-284, doi:10.1137/0608024 (NP-complete on complements of bipartite graphs).
- T. Kloks, D. Kratsch, and J. Spinrad, "Treewidth and pathwidth of cocomparability graphs of bounded dimension", Computing Science Notes 93/46, Eindhoven University of Technology (1993) (records both results).
