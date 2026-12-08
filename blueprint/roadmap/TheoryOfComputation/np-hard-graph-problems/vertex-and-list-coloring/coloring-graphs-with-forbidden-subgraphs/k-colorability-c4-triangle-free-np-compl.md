# GRAPH COLORING ON (C4, K3)-FREE GRAPHS is NP-complete

The decision problem GRAPH COLORING ON $(C_4, K_3)$-FREE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GRAPH K-COLORABILITY OF (C4,TRIANGLE)-FREE GRAPHS belongs to NP](k-colorability-c4-triangle-free-mem-np.md), and [SAT reduces to GRAPH K-COLORABILITY OF (C4,TRIANGLE)-FREE GRAPHS](sat-dec-poly-many-one-red-k-colorability.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [GRAPH COLORING ON (C4, K3)-FREE GRAPHS as a decision problem](k-colorability-c4-triangle-free-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GRAPH K-COLORABILITY OF (C4,TRIANGLE)-FREE GRAPHS belongs to NP](k-colorability-c4-triangle-free-mem-np.md)
- [SAT reduces to GRAPH K-COLORABILITY OF (C4,TRIANGLE)-FREE GRAPHS](sat-dec-poly-many-one-red-k-colorability.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (CHROMATIC NUMBER), the problem restricted here.
- D. Král', J. Kratochvíl, Zs. Tuza and G. J. Woeginger, "Complexity of coloring graphs without forbidden induced subgraphs", Graph-Theoretic Concepts in Computer Science (WG 2001), Lecture Notes in Computer Science 2204 (2001), 254-262, doi:10.1007/3-540-45477-2_23.
- M. Kamiński and V. V. Lozin, "Coloring edges and vertices of graphs without short or long cycles", Contributions to Discrete Mathematics 2 (2007), 61-66, doi:10.55016/ojs/cdm.v2i1.61890, Theorem 2.3 and Corollary 2.4.
