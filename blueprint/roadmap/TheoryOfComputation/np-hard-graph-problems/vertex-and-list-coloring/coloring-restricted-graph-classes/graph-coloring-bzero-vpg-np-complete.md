# GRAPH COLORING ON B0-VPG GRAPHS is NP-complete

The decision problem GRAPH COLORING ON $B_0$-VPG GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GRAPH K-COLORABILITY ON B₀-VPG GRAPHS belongs to NP](graph-coloring-bzero-vpg-mem-np.md), and [SAT reduces to GRAPH K-COLORABILITY ON B₀-VPG GRAPHS](sat-dec-poly-many-one-red-graph-coloring.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [GRAPH COLORING ON B0-VPG GRAPHS as a decision problem](graph-coloring-bzero-vpgdec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GRAPH K-COLORABILITY ON B₀-VPG GRAPHS belongs to NP](graph-coloring-bzero-vpg-mem-np.md)
- [SAT reduces to GRAPH K-COLORABILITY ON B₀-VPG GRAPHS](sat-dec-poly-many-one-red-graph-coloring.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (CHROMATIC NUMBER), the problem restricted here.
- A. Asinowski, E. Cohen, M. C. Golumbic, V. Limouzy, M. Lipshteyn, and M. Stern, "Vertex intersection graphs of paths on a grid", Journal of Graph Algorithms and Applications 16 (2012), 129-150, doi:10.7155/jgaa.00253, Theorem 8.
