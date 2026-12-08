# LINEAR ARBORICITY TWO RECOGNITION is NP-complete

The decision problem LINEAR ARBORICITY TWO RECOGNITION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [LINEAR ARBORICITY TWO RECOGNITION, the recognition of graphs of linear arboricity at most `2`, belongs to NP](part-01/linear-arboricity-two-recognition-mem-np.md), and [SAT reduces to LINEAR ARBORICITY TWO RECOGNITION, the recognition of graphs of linear arboricity at most `2`](part-01/sat-dec-poly-many-one-red-linear-arboric.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Linear Arboricity Two Recognition Dec](linear-arboricity-two-recognition-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [LINEAR ARBORICITY TWO RECOGNITION, the recognition of graphs of linear arboricity at most `2`, belongs to NP](part-01/linear-arboricity-two-recognition-mem-np.md)
- [SAT reduces to LINEAR ARBORICITY TWO RECOGNITION, the recognition of graphs of linear arboricity at most `2`](part-01/sat-dec-poly-many-one-red-linear-arboric.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- T. C. Shermer, "On rectangle visibility graphs III. External visibility and complexity", Proceedings of the 8th Canadian Conference on Computational Geometry (CCCG'96), 234-239 (1996), doi:10.1515/9780773591134-041 (Section 3, Theorem 3.1: "Linear Arboricity 2 is NP-complete", for simple graphs, by modifying Péroche's proof for multigraphs).
- B. Péroche, "Complexité de l'arboricité linéaire d'un graphe", RAIRO Recherche Opérationnelle 16 (1982), 125-129, doi:10.1051/ro/1982160201251 (Théorème 4).
- ISGCI (https://www.graphclasses.org/classes/gc_733.html), class linear arboricity <= 2, problem "Recognition": NP-complete, citing Shermer.
