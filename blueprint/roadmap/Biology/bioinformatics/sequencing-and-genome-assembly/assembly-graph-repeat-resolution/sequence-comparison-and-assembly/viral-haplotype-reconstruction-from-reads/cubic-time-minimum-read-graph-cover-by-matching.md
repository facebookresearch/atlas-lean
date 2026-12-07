# Cubic-time minimum read-graph cover by matching

This page concerns how to compute, and how fast, a smallest set of source-to-sink paths that visits every vertex of the read graph of aligned viral reads. This is the step that produces candidate haplotypes from the reads.

Let $R$ be a set of aligned, error-corrected reads from a population of haplotypes of common length $n$. Two reads overlap if they are aligned to a common position and agree if they coincide on their overlap; a read is redundant if another read covers it completely and agrees with it, and irredundant otherwise. The read graph $G_R$ is the directed acyclic graph with a source $s$, a sink $t$, one vertex per irredundant read, an edge $r_1 \to r_2$ whenever $r_1$ starts before $r_2$, they agree on a nonempty overlap, and no other path from $r_1$ to $r_2$ exists, and edges from $s$ to reads starting at position $1$ and from reads ending at position $n$ to $t$. A cover of $G_R$ is a set of $s$–$t$ paths covering all vertices, and a minimum cover is a cover with the fewest paths.

**Theorem.** If every vertex of $G_R$ lies on a directed $s$–$t$ path, a minimum cover is found by maximum bipartite matching in time at most cubic in the number of irredundant reads.

## Depends on

None.

## Proof depends on

None.

## Expansion

Reachability makes the irredundant reads a partial order, so a path cover is a chain cover. The matching reduction splits each read into an out-copy and an in-copy joined according to reachability, and each matched pair merges two chains, so the minimum chain cover has size equal to the number of reads minus the size of a maximum matching. The minimum cover is not unique, so extending chains to paths in different ways generates a set of candidate haplotypes for frequency estimation.

## Sources

- Eriksson N, Pachter L, Mitsuya Y, Rhee SY, Wang C, Gharizadeh B, Ronaghi M, Shafer RW, Beerenwinkel N. Viral population estimation using pyrosequencing. *PLoS Computational Biology* 4:e1000074 (2008), Results, "Haplotype reconstruction", Dilworth's Theorem, part (2). DOI <https://doi.org/10.1371/journal.pcbi.1000074>. PMCID PMC2323617.
