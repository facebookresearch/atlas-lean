# CHROMATIC NUMBER OF H-FREE GRAPHS is NP-complete

Let $H$ be a simple graph on the vertices $0, \dots, h-1$ that is not an induced subgraph of the path $P_4$ on four vertices, nor of the disjoint union $P_1 + P_3$ of a single vertex and a path on three vertices. Then the decision problem GRAPH COLORING ON $H$-FREE GRAPHS for this $H$ belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here a graph is an induced subgraph of another when some injective map between their vertex sets preserves both adjacency and non-adjacency.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CHROMATIC NUMBER OF `H`-FREE GRAPHS belongs to NP for every graph `H` that is not an induced subgraph of `P₄` or of `P₁ + P₃`](chromatic-number-hfree-graphs-mem-np.md), and [SAT reduces to CHROMATIC NUMBER OF `H`-FREE GRAPHS for every graph `H` that is not an induced subgraph of `P₄` or of `P₁ + P₃`](sat-dec-poly-many-one-red-chromatic-numb.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CHROMATIC NUMBER OF H-FREE GRAPHS as a decision problem](chromatic-number-hfree-graphs-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CHROMATIC NUMBER OF `H`-FREE GRAPHS belongs to NP for every graph `H` that is not an induced subgraph of `P₄` or of `P₁ + P₃`](chromatic-number-hfree-graphs-mem-np.md)
- [SAT reduces to CHROMATIC NUMBER OF `H`-FREE GRAPHS for every graph `H` that is not an induced subgraph of `P₄` or of `P₁ + P₃`](sat-dec-poly-many-one-red-chromatic-numb.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (CHROMATIC NUMBER), the problem restricted here.
- D. Král', J. Kratochvíl, Zs. Tuza and G. J. Woeginger, "Complexity of coloring graphs without forbidden induced subgraphs", Graph-Theoretic Concepts in Computer Science (WG 2001), Lecture Notes in Computer Science 2204 (2001), 254-262, doi:10.1007/3-540-45477-2_23.
