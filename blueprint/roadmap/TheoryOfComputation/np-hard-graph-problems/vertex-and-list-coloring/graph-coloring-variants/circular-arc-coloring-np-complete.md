# CIRCULAR-ARC GRAPH COLORING is NP-complete

The decision problem CIRCULAR-ARC GRAPH COLORING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GRAPH K-COLORABILITY of circular-arc graphs belongs to NP](circular-arc-coloring-mem-np.md), and [SAT reduces to GRAPH K-COLORABILITY of circular-arc graphs](sat-dec-poly-many-one-red-circular-arc-c.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CIRCULAR-ARC GRAPH COLORING as a decision problem](circular-arc-coloring-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GRAPH K-COLORABILITY of circular-arc graphs belongs to NP](circular-arc-coloring-mem-np.md)
- [SAT reduces to GRAPH K-COLORABILITY of circular-arc graphs](sat-dec-poly-many-one-red-circular-arc-c.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (comment: NP-complete for circular arc graphs, even given their representation as families of arcs).
- M. R. Garey, D. S. Johnson, G. L. Miller and C. H. Papadimitriou, "The complexity of coloring circular arcs and chords", SIAM Journal on Algebraic and Discrete Methods 1(2) (1980), 216-227, doi:10.1137/0601025.
