# Read-graph path covers spell explaining sets

This page concerns sets of source-to-sink paths in the read graph of aligned viral reads that together visit every read vertex. It asks what the haplotypes spelled by such a set of paths say about the reads.

Let $R$ be a set of aligned, error-corrected reads from a population of haplotypes of common length $n$. Two reads overlap if they are aligned to a common position and agree if they coincide on their overlap; a read is redundant if another read covers it completely and agrees with it. The read graph $G_R$ is the directed acyclic graph with a source $s$, a sink $t$, one vertex per irredundant read, an edge $r_1 \to r_2$ whenever $r_1$ starts before $r_2$, they agree on a nonempty overlap, and no other path from $r_1$ to $r_2$ exists, and edges from $s$ to reads starting at position $1$ and from reads ending at position $n$ to $t$. A haplotype is completely consistent with $R$ if it can be constructed from a subset of overlapping reads of $R$ that agree on their overlaps; every $s$–$t$ path of $G_R$ spells one. A set of haplotypes is an explaining set for $R$ if every read of $R$ is a substring of one of them.

**Proposition.** If every vertex of $G_R$ lies on a directed $s$–$t$ path, then every set of $s$–$t$ paths covering all vertices spells an explaining set of completely consistent haplotypes.

## Depends on

None.

## Proof depends on

- [Read-graph criterion for explaining haplotypes](read-graph-criterion-for-explaining-haplotypes.md)

## Remarks

The source adds: "The proposition implies that an explaining set of completely consistent haplotypes is precisely a set of paths in the read graph from the source to the sink, such that all vertices of the read graph are covered by at least one path" (Results, "Haplotype reconstruction"); this fails, see the Expansion.

## Expansion

The following is derived here, not stated in the source. An $s$–$t$ path spells a full-length sequence assembled from the reads on it: consecutive reads overlap and agree, and along the path both start and end positions increase, since a read inside its predecessor and agreeing with it would be redundant, so reads on the path that cover a common position agree there, and the sequence is completely consistent. When the paths cover every vertex, every irredundant read lies in one of these haplotypes, and every redundant read lies in an irredundant read that agrees with it, since a read covering it and agreeing with it is strictly longer, so following such reads ends at an irredundant one. The converse fails. Take $n=3$, the alphabet $\{0,1\}$, positions from $1$, and the reads $X$ starting at $1$ with $00$, $W$ starting at $2$ with $00$, $Y$ starting at $1$ with $001$ and $Z$ starting at $1$ with $10$. Then $X$ is redundant (inside $Y$, agreeing with it), the paths $s\to Y\to t$ and $s\to Z\to W\to t$ cover every vertex, and $\{000, 001, 100\}$ is an explaining set of completely consistent haplotypes although no $s$–$t$ path spells $000$.

## Sources

- Eriksson N, Pachter L, Mitsuya Y, Rhee SY, Wang C, Gharizadeh B, Ronaghi M, Shafer RW, Beerenwinkel N. Viral population estimation using pyrosequencing. *PLoS Computational Biology* 4:e1000074 (2008), Results, "Haplotype reconstruction", the paragraph defining a cover of the read graph. DOI <https://doi.org/10.1371/journal.pcbi.1000074>. PMCID PMC2323617.
