# CIRCLE GRAPH K-COLORABILITY is NP-complete for every fixed K ≥ 4

For every natural number $K \ge 4$, the decision problem CIRCLE GRAPH K-COLORABILITY belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GRAPH K-COLORABILITY of circle graphs belongs to NP for every fixed `K ≥ 4`](circle-graph-fixed-kcoloring-mem-np.md), and [SAT reduces to GRAPH K-COLORABILITY of circle graphs for every fixed `K ≥ 4`](sat-dec-poly-many-one-red-circle-graph-f.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CIRCLE GRAPH K-COLORABILITY as a decision problem](circle-graph-fixed-kcoloring-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GRAPH K-COLORABILITY of circle graphs belongs to NP for every fixed `K ≥ 4`](circle-graph-fixed-kcoloring-mem-np.md)
- [SAT reduces to GRAPH K-COLORABILITY of circle graphs for every fixed `K ≥ 4`](sat-dec-poly-many-one-red-circle-graph-f.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY.
- W. Unger, "On the k-colouring of circle-graphs", STACS 88, Lecture Notes in Computer Science 294 (1988), 61-72, doi:10.1007/BFb0035832.
- P. Bachmann, I. Rutter and P. Stumpf, "On 3-coloring circle graphs", Journal of Graph Algorithms and Applications 28 (2024), 389-402, doi:10.7155/jgaa.v28i1.2991.
