# PLANAR SUPPORT OF A HYPERGRAPH (PLANAR VENN DIAGRAM) is NP-complete

The decision problem PLANAR SUPPORT OF A HYPERGRAPH (PLANAR VENN DIAGRAM) belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PLANAR SUPPORT OF A HYPERGRAPH (PLANAR VENN DIAGRAM) belongs to NP](hypergraph-planar-support-mem-np.md), and [SAT reduces to PLANAR SUPPORT OF A HYPERGRAPH (PLANAR VENN DIAGRAM)](sat-dec-poly-many-one-red-hypergraph-pla.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PLANAR SUPPORT OF A HYPERGRAPH (PLANAR VENN DIAGRAM) as a decision problem](hypergraph-planar-support-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PLANAR SUPPORT OF A HYPERGRAPH (PLANAR VENN DIAGRAM) belongs to NP](hypergraph-planar-support-mem-np.md)
- [SAT reduces to PLANAR SUPPORT OF A HYPERGRAPH (PLANAR VENN DIAGRAM)](sat-dec-poly-many-one-red-hypergraph-pla.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson and H. O. Pollak, "Hypergraph planarity and the complexity of drawing Venn diagrams", Journal of Graph Theory 11(3) (1987), 309-325, doi:10.1002/jgt.3190110306 (abstract: "We conclude by showing that the general problem of determining whether such diagrams exist is NP-complete.").
- K. Buchin, M. van Kreveld, H. Meijer, B. Speckmann and K. Verbeek, "On planar supports for hypergraphs", Journal of Graph Algorithms and Applications 15(4) (2011), 533-549, doi:10.7155/jgaa.00237 (abstract: "A graph `G` is a support for a hypergraph `H = (V, S)` if the vertices of `G` correspond to the vertices of `H` such that for each hyperedge `S_i ∈ S` the subgraph of `G` induced by `S_i` is connected. `G` is a planar support if it is a support and planar. Johnson and Pollak proved that it is NP-complete to decide if a given hypergraph has a planar support.").
