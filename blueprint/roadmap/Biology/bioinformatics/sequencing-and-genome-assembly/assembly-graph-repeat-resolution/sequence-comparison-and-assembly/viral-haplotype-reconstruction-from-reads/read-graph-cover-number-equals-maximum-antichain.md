# Read-graph cover number equals maximum antichain

This page concerns the smallest number of source-to-sink paths needed to visit every vertex of the read graph of aligned viral reads. This is the parsimony quantity used to bound how many haplotypes a viral population must contain.

Let $R$ be a set of aligned, error-corrected reads from a population of haplotypes of common length $n$. Two reads overlap if they are aligned to a common position and agree if they coincide on their overlap; a read is redundant if another read covers it completely and agrees with it. The read graph $G_R$ is the directed acyclic graph with a source $s$, a sink $t$, one vertex per irredundant read, an edge $r_1 \to r_2$ whenever $r_1$ starts before $r_2$, they agree on a nonempty overlap, and no other path from $r_1$ to $r_2$ exists, and edges from $s$ to reads starting at position $1$ and from reads ending at position $n$ to $t$. Two vertices are joined by a path if there is a directed path in $G_R$ from one of them to the other.

**Theorem.** Suppose every vertex of $G_R$ lies on a directed $s$–$t$ path, and call a set of $s$–$t$ paths covering all vertices a cover. Then every minimum such cover has the same size, namely the largest number of vertices no two of which are joined by a path.

## Depends on

None.

## Proof depends on

- [Dilworth's theorem](../../../../../../Combinatorics/partially-ordered-sets/dilworth-s-theorem/dilworth-decomposition.md)

## Expansion

Reachability makes the irredundant reads a partial order, so a path cover is a chain cover, and Dilworth's theorem equates the minimum number of chains with the maximum antichain. The minimum cover is a lower bound on the number of haplotypes in the population.

## Sources

- Eriksson N, Pachter L, Mitsuya Y, Rhee SY, Wang C, Gharizadeh B, Ronaghi M, Shafer RW, Beerenwinkel N. Viral population estimation using pyrosequencing. *PLoS Computational Biology* 4:e1000074 (2008), Results, "Haplotype reconstruction", Dilworth's Theorem, part (1). DOI <https://doi.org/10.1371/journal.pcbi.1000074>. PMCID PMC2323617.
