# Intermediate genomes as non-crossing chords

This page asks which genomes can occur in an optimal double-cut-and-join (DCJ) sorting scenario between two genomes on the same genes, when every DCJ acts within one component of the breakpoint graph. It describes such genomes by how their adjacencies sit when drawn on the circular breakpoint graph.

**Setting.** Genomes $A$ and $B$ on the same $n$ genes are sets of adjacencies between gene extremities, and $d(\cdot,\cdot)$ is the DCJ distance, the minimum number of DCJ operations needed to transform one genome into the other. In the circular breakpoint graph $BP(A,B)$, the vertices are the gene extremities, and the edges are the adjacencies of $A$ (*$A$-edges*) and of $B$ (*$B$-edges*). Telomere vertices are added so that every component is an alternating cycle of $A$-edges and $B$-edges, an *$AB$-cycle*. A DCJ applied to one genome removes two of its edges and reconnects the four endpoints differently, and $d(A,B) = n - c$, where $c$ is the number of $AB$-cycles and $n$ counts genes including the added telomere pairs. A genome $M$ is an *intermediate genome* of $A$ and $B$ if it occurs in some optimal DCJ sorting scenario $A = M_0, M_1, \dots, M_k = B$ with $k = d(A,B)$, where each $M_i$ is obtained from $M_{i-1}$ by one DCJ. Equivalently, $d(A,M) + d(M,B) = d(A,B)$. An *independent component scenario* is one in which every DCJ acts within a single component of the breakpoint graph. An edge of $M$ is a *chord inside an $AB$-cycle* when it joins two vertices of the same $AB$-cycle. Two such chords *cross* when, with the cycle drawn as a circle, their endpoints alternate around it.

**Theorem.** A genome $M$ is an intermediate genome of $A$ and $B$ in an independent component scenario if and only if every edge (adjacency) of $M$ is a chord inside an $AB$-cycle of $BP(A,B)$, no two such chords cross, and the edges of $M$ cover all vertices of $BP(A,B)$.

## Depends on

- [Double-cut-and-join distance formula](../../double-cut-and-join-distance/dcj-distance.md)

## Proof depends on

- [Double-cut-and-join distance formula](../../double-cut-and-join-distance/dcj-distance.md)

## Expansion

*Necessity.* If a DCJ moved an intermediate genome $M$ strictly closer to $A$ without moving it away from $B$, the triangle inequality $d(A,B) \le d(A,M') + d(M',B) < d(A,M) + d(M,B) = d(A,B)$ would fail (Lemma 1). An optimal DCJ splits a cycle into two, and the two new edges never cross. Crossing chords would allow a DCJ that uncrosses them and splits one $AM$-cycle without merging any $BM$-cycles, which contradicts Lemma 1 (Lemma 2). *Sufficiency.* By induction on the number of chords, an $AB$-cycle with $2n$ vertices and $n$ non-crossing covering $M$-edges yields $AM$- and $BM$-cycle counts summing to $n+1$ (Lemma 3). Summing over the $c$ cycles gives $c_{AM} + c_{BM} = n + c$, hence $d(A,M) + d(M,B) = (n - c_{AM}) + (n - c_{BM}) = n - c = d(A,B)$ (Lemma 4).

## Sources

- P. Feijão, "Reconstruction of ancestral gene orders using intermediate genomes", BMC Bioinformatics 16 (Suppl. 14) (2015) S3, section "Properties of intermediate genomes", Theorem 1, <https://doi.org/10.1186/1471-2105-16-S14-S3>, PMCID PMC4602182.
