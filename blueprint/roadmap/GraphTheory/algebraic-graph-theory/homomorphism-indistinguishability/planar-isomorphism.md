# Planar isomorphism of graphs

Two finite simple graphs $G$ and $H$ are **planar isomorphic**, written $G\cong_{\mathcal P}H$, if every finite simple planar graph $K$ satisfies

$$\hom(K,G)=\hom(K,H).$$

Only the test graph $K$ must be planar: it admits a drawing in the plane with no edge crossings. Neither target is required to be planar, and the definition asks for no map between the targets.

## Remarks

Mančinska and Roberson allow loops, but not parallel edges, in their graphs. For simple targets the two test classes give exactly the same comparison: any planar test graph with a loop contributes zero on both sides. For simple test graphs, planarity can equivalently be expressed using a straight-line planar drawing.

## Depends on

- [Finite simple graph](../../planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Graph homomorphism count](graph-homomorphism-count.md)
- [Straight-line planar graph](../../planar-graphs-and-minors/straight-line-planar-drawings/is-planar.md)

## Proof depends on

- [A graph with a loop has no homomorphism to a simple graph](looped-source-loopless-target.md)

## Sources

- L. Mančinska and D. E. Roberson, “Quantum isomorphism is equivalent to equality of homomorphism counts from planar graphs,” [FOCS 2020, pp. 661–672](https://doi.org/10.1109/FOCS46700.2020.00067). See [arXiv:1910.06958v2](https://arxiv.org/abs/1910.06958v2), Definition 7.1; §2.1 and the note after Definition 2.1 on loops; and §4, Definition 4.1 and Remark 4.3 on Fáry’s theorem.
