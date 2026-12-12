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

The source's claims beyond the statement above.

> The most commonly used genome-wide MSAs cannot be completed to supergenomes. The MSAs produced by the multiz pipeline are usually not irredundant: different intervals of the “reference sequence” may be aligned to the same interval of another assembly. While multiz [11] alignments are injective this is in general not the case with the EPO [12] alignments.

(Gärtner et al. 2018, p. 3, after Definition 2.) The source states this about alignment software without proof.

> Now consider an MSA $\mathcal A$ and an arbitrary order $<$ of the alignment blocks of $\mathcal A$. Then there is a (unique) function $\varphi$ that maps the pairs $(B, k)$ injectively to the interval $[1, n]$, where $n = \sum_{B \in \mathcal A} \ell(B)$ is the total number of columns in $\mathcal A$ such that $\varphi(B, i) < \varphi(B', i')$ whenever $B < B'$ or $B = B'$ and $i < i'$. If $\mathcal A$ is a supergenome, then $\varphi(f)$ is clearly an injective function from a genome assembly $G$ to $[1, n]$.

> As pointed out in [17], the existence of a coordinate system for the supergenome $\mathcal A$ is independent of the block order $<$.

(Gärtner et al. 2018, p. 3, after Definition 2; $f$ is the map from positions to block–column pairs defined there, which the [Coordinate](coordinate.md) page states for one valid assembly.) The source gives no proof of either statement, and credits the second to its reference [17], Herbig, Jäger, Battke and Nieselt (2012).

> Definition 3 Given three blocks $A, B, C \in \mathcal A$, we say that $C$ is between $A$ and $B$ with respect to $G$ if $\pi_G(C)$ is between $\pi_G(A)$ and $\pi_G(B)$. The ternary relation $\mathcal C(\mathcal A)$ is the defined by $(A, C, B) \in \mathcal C(\mathcal A)$ whenever $C$ is between $A$ and $B$ for some assembly $G$.

> We note that contradicting betweenness relations resulting from different genome assemblies $G$ are to be expected, i.e., the relation $\mathcal C(\mathcal A)$ will in general not satisfy the properties of a well-formed betweenness relation.

(Gärtner et al. 2018, p. 3, Definition 3 and the remark after it.) The source gives no proof of the remark. [Respects Betweenness](respects-betweenness.md) asks an order of the blocks to respect betweenness only between same-colour neighbours.

## Sources

- F. Gärtner, C. Höner zu Siederdissen, L. Müller and P. F. Stadler, "Coordinate systems for supergenomes", Algorithms for Molecular Biology 13 (2018) 15, <https://doi.org/10.1186/s13015-018-0133-4>: Definitions 1–5 and Lemma 1 (pp. 2–4), and Definitions 6–8 and Lemmas 2–4.
