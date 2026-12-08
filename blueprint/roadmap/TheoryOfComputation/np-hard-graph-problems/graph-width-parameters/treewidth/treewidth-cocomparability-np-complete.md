# TREEWIDTH ON COCOMPARABILITY GRAPHS is NP-complete

The decision problem TREEWIDTH ON COCOMPARABILITY GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TREEWIDTH OF COCOMPARABILITY GRAPHS belongs to NP](treewidth-cocomparability-mem-np.md), and [SAT reduces to TREEWIDTH OF COCOMPARABILITY GRAPHS](sat-dec-poly-many-one-red-treewidth-coco.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TREEWIDTH ON COCOMPARABILITY GRAPHS as a decision problem](treewidth-cocomparability-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TREEWIDTH OF COCOMPARABILITY GRAPHS belongs to NP](treewidth-cocomparability-mem-np.md)
- [SAT reduces to TREEWIDTH OF COCOMPARABILITY GRAPHS](sat-dec-poly-many-one-red-treewidth-coco.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- H. L. Bodlaender, "A tourist guide through treewidth", Acta Cybernetica 11 (1993), 1-21 (Table 1: TREEWIDTH is NP-complete on cocomparability graphs, citing Arnborg, Corneil and Proskurowski and Habib and Möhring).
- S. Arnborg, D. G. Corneil and A. Proskurowski, "Complexity of finding embeddings in a k-tree", SIAM Journal on Algebraic and Discrete Methods 8 (1987), 277-284, doi:10.1137/0608024.
- M. Habib and R. H. Möhring, "Treewidth of cocomparability graphs and a new order-theoretic parameter", Order 11 (1994), 47-60, doi:10.1007/BF01462229.
- H. L. Bodlaender, É. Bonnet, L. Jaffke, D. Knop, P. T. Lima, M. Milanič, S. Ordyniak, S. Pandey and O. Suchý, "Treewidth is NP-complete on cubic graphs", Electronic Journal of Combinatorics 32(3) (2025), #P3.36, doi:10.37236/13205 (arXiv:2301.10031, Corollary 3.2: "Treewidth is NP-complete on co-bipartite graphs", attributed in Section 1 to Arnborg, Corneil and Proskurowski).
