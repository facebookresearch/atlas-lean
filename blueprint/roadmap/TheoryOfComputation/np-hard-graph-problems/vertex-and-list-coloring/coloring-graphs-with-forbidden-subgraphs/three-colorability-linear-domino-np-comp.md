# 3-COLORABILITY OF LINEAR DOMINO GRAPHS OF MAXIMUM DEGREE 4 is NP-complete

The decision problem 3-COLORABILITY OF LINEAR DOMINO GRAPHS OF MAXIMUM DEGREE 4 belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [3-COLORABILITY OF LINEAR DOMINO GRAPHS OF MAXIMUM DEGREE 4 belongs to NP](three-colorability-linear-domino-max-deg-2.md), and [SAT reduces to 3-COLORABILITY OF LINEAR DOMINO GRAPHS OF MAXIMUM DEGREE 4](sat-dec-poly-many-one-red-three-colorabi-8.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [3-COLORABILITY OF LINEAR DOMINO GRAPHS OF MAXIMUM DEGREE 4 as a decision problem](three-colorability-linear-domino-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [3-COLORABILITY OF LINEAR DOMINO GRAPHS OF MAXIMUM DEGREE 4 belongs to NP](three-colorability-linear-domino-max-deg-2.md)
- [SAT reduces to 3-COLORABILITY OF LINEAR DOMINO GRAPHS OF MAXIMUM DEGREE 4](sat-dec-poly-many-one-red-three-colorabi-8.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY.
- Yu. Metelsky and R. Tyshkevich, "Line graphs of Helly hypergraphs", SIAM Journal on Discrete Mathematics 16(3) (2003), 438-448, doi:10.1137/S089548019936521X.
- D. Král', J. Kratochvíl, Zs. Tuza and G. J. Woeginger, "Complexity of coloring graphs without forbidden induced subgraphs", Graph-Theoretic Concepts in Computer Science (WG 2001), Lecture Notes in Computer Science 2204 (2001), 254-262, doi:10.1007/3-540-45477-2_23 (NP-completeness on the subclass of $(K_4, \text{claw}, \text{diamond})$-free graphs, all of which have maximum degree at most 4).
- ISGCI (Information System on Graph Classes and their Inclusions), class linear domino ∩ maximum degree 4 (gc_718), problem 3-Colourability: NP-complete [Metelsky and Tyshkevich 2003].
