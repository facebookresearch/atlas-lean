# Supergenome coordinate systems

Linear coordinate systems for whole-genome multiple alignments, obtained by ordering alignment blocks so that the orders of all constituent genomes are respected as far as possible.

The pages follow Gärtner, Höner zu Siederdissen, Müller and Stadler. Most of the material is definitional: an assembly, a multiple alignment, the three conditions that make it a supergenome, the supergenome graph and the coordinates are constructions, and their pages state them. The results are properties of these constructions: the interval order of one assembly, the predecessors and successors in it, and the decomposition of each colour of the supergenome graph into directed paths. Choosing an order of all the blocks that respects betweenness is a separate problem, stated under "Ordering the blocks".

## Alignments and supergenomes

- [Assembly](assembly.md)
- [Multiple Alignment](multiple-alignment.md)
- [Stop](stop.md)
- [Covers](covers.md)
- [Complete](complete.md)
- [Irredundant](irredundant.md)
- [Valid](valid.md)
- [Is Supergenome](is-supergenome.md)
- [Projection](projection.md)
- [Support](support.md)
- [Is Supergenome iff](is-supergenome-iff.md)

## Coordinates

- [Position](position.md)
- [Position](position-2.md)
- [Position bijective](position-bijective.md)
- [Column](column.md)
- [Column injective](column-injective.md)
- [Coordinate](coordinate.md)
- [Coordinate position](coordinate-position.md)

## The interval order of one assembly

- [Stop le start](stop-le-start.md)
- [Before](before.md)
- [Before or before](before-or-before.md)
- [Precedes](precedes.md)
- [Starts](starts.md)
- [Rank](rank.md)
- [Rank](rank-2.md)
- [Rank bijective](rank-bijective.md)
- [Start at rank](start-at-rank.md)
- [Before iff rank](before-iff-rank.md)
- [Precedes iff rank](precedes-iff-rank.md)
- [Predecessor unique](predecessor-unique.md)
- [Successor unique](successor-unique.md)
- [Between of neighbors](between-of-neighbors.md)
- [Card starts pos iff](card-starts-pos-iff.md)
- [Stop eq start of precedes](stop-eq-start-of-precedes.md)
- [Blocks On](blocks-on.md)
- [Block Before](block-before.md)
- [Strict Total Order On Contig](strict-total-order-on-contig.md)

## The supergenome graph

- [Edge](edge.md)
- [Quiver](quiver.md)
- [Visited](visited.md)
- [Path Vertices](path-vertices.md)
- [Path Vertices rank](path-vertices-rank.md)
- [Edge path Vertices iff](edge-path-vertices-iff.md)
- [Color Degree Bounds](color-degree-bounds.md)
- [Between Of Adjacent](between-of-adjacent.md)
- [Color Acyclic](color-acyclic.md)
- [Color Path Decomposition](color-path-decomposition.md)

## Ordering the blocks

- [Respects Betweenness](respects-betweenness.md)
- [Colored multigraph betweenness is NP-complete](colored-multigraph-betweenness-is-np-complete.md)

## Remarks

Gärtner et al. (2018, p. 3) discuss how the alignment conditions can fail in practice. Any fixed order numbers the columns by block and then within each block. The order need not satisfy all colours: the linked [betweenness constraint](respects-betweenness.md) tests pairs of same-colour neighbours.

## Sources

- F. Gärtner, C. Höner zu Siederdissen, L. Müller and P. F. Stadler, "Coordinate systems for supergenomes", Algorithms for Molecular Biology 13 (2018) 15, <https://doi.org/10.1186/s13015-018-0133-4>: Definitions 1–5 and Lemma 1 (pp. 2–4), and Definitions 6–8 and Lemmas 2–4.
