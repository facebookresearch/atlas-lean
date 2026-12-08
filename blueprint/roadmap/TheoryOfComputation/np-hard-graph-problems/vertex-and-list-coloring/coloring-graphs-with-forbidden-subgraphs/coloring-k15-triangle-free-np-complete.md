# GRAPH COLORING ON (K1,5, K3)-FREE GRAPHS is NP-complete

The decision problem GRAPH COLORING ON $(K_{1,5}, K_3)$-FREE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GRAPH K-COLORABILITY on `(K_{1,5}, triangle)`-free graphs belongs to NP](coloring-k15-triangle-free-mem-np.md), and [SAT reduces to GRAPH K-COLORABILITY on `(K_{1,5}, triangle)`-free graphs](sat-dec-poly-many-one-red-coloring-k15-t.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [GRAPH COLORING ON (K1,5, K3)-FREE GRAPHS as a decision problem](coloring-k15-triangle-free-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GRAPH K-COLORABILITY on `(K_{1,5}, triangle)`-free graphs belongs to NP](coloring-k15-triangle-free-mem-np.md)
- [SAT reduces to GRAPH K-COLORABILITY on `(K_{1,5}, triangle)`-free graphs](sat-dec-poly-many-one-red-coloring-k15-t.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- F. Maffray and M. Preissmann, "On the NP-completeness of the k-colorability problem for triangle-free graphs", Discrete Mathematics 162 (1996), 313-317, doi:10.1016/S0012-365X(97)89267-9 (3-colorability is NP-complete for triangle-free graphs of maximum degree 4).
- P. A. Golovach, M. Johnson, D. Paulusma, and J. Song, "A survey on the computational complexity of coloring graphs with forbidden subgraphs", Journal of Graph Theory 84 (2017), 331-363, doi:10.1002/jgt.22028, Theorem 16 and Theorem 21(i).6 ("3-Colouring is NP-complete for (C₃, K₁,ᵣ)-free graphs for all r ≥ 5").
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY.
