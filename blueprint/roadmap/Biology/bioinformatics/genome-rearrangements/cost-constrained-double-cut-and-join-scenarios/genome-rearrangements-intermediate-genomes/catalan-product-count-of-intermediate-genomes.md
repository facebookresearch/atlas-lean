# Catalan product count of intermediate genomes

This page asks how many genomes can occur in an optimal double-cut-and-join (DCJ) sorting scenario between two genomes on the same genes, when every DCJ acts within one component of the breakpoint graph. It counts these genomes from the sizes of the cycles of the circular breakpoint graph.

**Setting.** Genomes $A$ and $B$ on the same genes are sets of adjacencies between gene extremities. In the circular breakpoint graph $BP(A,B)$, the vertices are the gene extremities, and the edges are the adjacencies of $A$ and of $B$. Telomere vertices are added so that every component is an alternating cycle of $A$-edges and $B$-edges, an *$AB$-cycle*. For an $AB$-cycle $K$, $|K|$ is its number of vertices. A genome $M$ is an *intermediate genome* of $A$ and $B$ if it occurs in some optimal DCJ sorting scenario from $A$ to $B$. An *independent component scenario* is one in which every DCJ acts within a single component of the breakpoint graph. A *perfect non-crossing chord diagram* on an $AB$-cycle is a set of chords, each joining two vertices of the cycle, such that no two chords cross when the cycle is drawn as a circle and every vertex of the cycle lies on exactly one chord. $IG(A,B)$ denotes the number of intermediate genomes of $A$ and $B$ in independent component scenarios. By [Intermediate genomes as non-crossing chords](intermediate-genomes-as-non-crossing-chords.md), these are the genomes whose edges are non-crossing chords inside the $AB$-cycles covering all vertices of $BP(A,B)$.

**Theorem.** Consider the intermediate genomes of $A$ and $B$ in independent component scenarios. An $AB$-cycle with $2n$ vertices admits exactly the Catalan number $C_n = \frac{1}{n+1}\binom{2n}{n}$ perfect non-crossing chord diagrams, so the number of such intermediate genomes is

$$IG(A,B) = \prod_{K \in BP(A,B)} C_{|K|/2},$$

the product over the $AB$-cycles $K$ with $|K|$ vertices.

## Depends on

- [Intermediate genomes as non-crossing chords](intermediate-genomes-as-non-crossing-chords.md)

## Proof depends on

- [Intermediate genomes as non-crossing chords](intermediate-genomes-as-non-crossing-chords.md)
- [Counting noncrossing perfect matchings](../../../../../Combinatorics/set-partitions/noncrossing-partitions/noncrossing-pair-partitions-and-the-catalan-count/card-nc-matching.md)

## Expansion

Choosing an intermediate genome therefore amounts to choosing independently, in each cycle, one non-crossing perfect matching of its vertices, which gives the Catalan product.

## Sources

- P. Feijão, "Reconstruction of ancestral gene orders using intermediate genomes", BMC Bioinformatics 16 (Suppl. 14) (2015) S3, section "Counting intermediate genomes", Eq. (2), <https://doi.org/10.1186/1471-2105-16-S14-S3>, PMCID PMC4602182.
