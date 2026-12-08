# 3-COLORABILITY OF (K4, claw, diamond)-FREE GRAPHS is NP-complete

The decision problem 3-COLORABILITY OF $(K_4, \text{claw}, \text{diamond})$-FREE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [3-COLORABILITY OF (K4, CLAW, DIAMOND)-FREE GRAPHS belongs to NP](three-colorability-k4-claw-diamond-free-2-2.md), and [SAT reduces to 3-COLORABILITY OF (K4, CLAW, DIAMOND)-FREE GRAPHS](sat-dec-poly-many-one-red-three-colorabi-7.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [3-COLORABILITY OF (K4, claw, diamond)-FREE GRAPHS as a decision problem](three-colorability-k4-claw-diamond-free.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [3-COLORABILITY OF (K4, CLAW, DIAMOND)-FREE GRAPHS belongs to NP](three-colorability-k4-claw-diamond-free-2-2.md)
- [SAT reduces to 3-COLORABILITY OF (K4, CLAW, DIAMOND)-FREE GRAPHS](sat-dec-poly-many-one-red-three-colorabi-7.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY.
- D. Král', J. Kratochvíl, Zs. Tuza and G. J. Woeginger, "Complexity of coloring graphs without forbidden induced subgraphs", Graph-Theoretic Concepts in Computer Science (WG 2001), Lecture Notes in Computer Science 2204 (2001), 254-262, doi:10.1007/3-540-45477-2_23.
- P. A. Golovach, M. Johnson, D. Paulusma and J. Song, "A survey on the computational complexity of coloring graphs with forbidden subgraphs", Journal of Graph Theory 84 (2017), 331-363, doi:10.1002/jgt.22028, Section 3, proof of Theorem 21 (i) 2 (arXiv:1407.1482v8).
- ISGCI (Information System on Graph Classes and their Inclusions), class $(K_4, \text{claw}, \text{diamond})$-free (gc_919), problem 3-Colourability: NP-complete [Král' et al. 2001].
- Yu. Metelsky and R. Tyshkevich, "Line graphs of Helly hypergraphs", SIAM Journal on Discrete Mathematics 16(3) (2003), 438-448, doi:10.1137/S089548019936521X (the same problem, stated for linear domino graphs, that is claw-free and diamond-free graphs, of maximum degree at most 4: such a graph without $K_4$ has maximum degree at most 4, and a 3-colorable graph contains no $K_4$).
