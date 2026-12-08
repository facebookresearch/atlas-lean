# GRAPH COLORING ON (K4, claw, diamond)-FREE GRAPHS is NP-complete

The decision problem GRAPH COLORING ON $(K_4, \text{claw}, \text{diamond})$-FREE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GRAPH K-COLORABILITY on `(K_4, claw, diamond)`-free graphs belongs to NP](coloring-k4-claw-diamond-free-mem-np.md), and [SAT reduces to GRAPH K-COLORABILITY on `(K_4, claw, diamond)`-free graphs](sat-dec-poly-many-one-red-coloring-k4-cl.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [GRAPH COLORING ON (K4, claw, diamond)-FREE GRAPHS as a decision problem](coloring-k4-claw-diamond-free-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GRAPH K-COLORABILITY on `(K_4, claw, diamond)`-free graphs belongs to NP](coloring-k4-claw-diamond-free-mem-np.md)
- [SAT reduces to GRAPH K-COLORABILITY on `(K_4, claw, diamond)`-free graphs](sat-dec-poly-many-one-red-coloring-k4-cl.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. Král', J. Kratochvíl, Z. Tuza, and G. J. Woeginger, "Complexity of coloring graphs without forbidden induced subgraphs", Graph-Theoretic Concepts in Computer Science (WG 2001), LNCS 2204, 254-262, doi:10.1007/3-540-45477-2_23 (3-colorability is NP-complete for (K₄, K₁,₃, diamond)-free graphs).
- P. A. Golovach, M. Johnson, D. Paulusma, and J. Song, "A survey on the computational complexity of coloring graphs with forbidden subgraphs", Journal of Graph Theory 84 (2017), 331-363, doi:10.1002/jgt.22028, proof of Theorem 21(i).2 (records that result).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY.
