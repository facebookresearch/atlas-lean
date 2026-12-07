# 3-COLORABILITY OF C6-FREE GRAPHS is NP-complete

The decision problem 3-COLORABILITY OF $C_6$-FREE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [3-COLORABILITY OF C6-FREE GRAPHS belongs to NP](three-colorability-c6-free-mem-np.md), and [SAT reduces to 3-COLORABILITY OF C6-FREE GRAPHS](sat-dec-poly-many-one-red-three-colorabi-4.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [3-COLORABILITY OF C6-FREE GRAPHS as a decision problem](three-colorability-c6-free-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [3-COLORABILITY OF C6-FREE GRAPHS belongs to NP](three-colorability-c6-free-mem-np.md)
- [SAT reduces to 3-COLORABILITY OF C6-FREE GRAPHS](sat-dec-poly-many-one-red-three-colorabi-4.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY.
- M. Kamiński and V. V. Lozin, "Coloring edges and vertices of graphs without short or long cycles", Contributions to Discrete Mathematics 2 (2007), 61-66, doi:10.55016/ojs/cdm.v2i1.61890, Theorem 2.3.
- D. Král', J. Kratochvíl, Zs. Tuza and G. J. Woeginger, "Complexity of coloring graphs without forbidden induced subgraphs", Graph-Theoretic Concepts in Computer Science (WG 2001), Lecture Notes in Computer Science 2204 (2001), 254-262, doi:10.1007/3-540-45477-2_23.
- P. A. Golovach, M. Johnson, D. Paulusma and J. Song, "A survey on the computational complexity of coloring graphs with forbidden subgraphs", Journal of Graph Theory 84 (2017), 331-363, doi:10.1002/jgt.22028, Section 2.1 (before Theorem 4; arXiv:1407.1482v8).
- ISGCI (Information System on Graph Classes and their Inclusions), class $C_6$-free (gc_436), problem 3-Colourability: NP-complete [Král' et al. 2001].
