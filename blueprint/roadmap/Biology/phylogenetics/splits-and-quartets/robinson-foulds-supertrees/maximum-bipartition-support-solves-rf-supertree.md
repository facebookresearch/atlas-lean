# Maximum bipartition support solves RF supertree

This page is about the Robinson–Foulds supertree problem for a set of unrooted source trees on overlapping leafsets. It asks how a binary tree with the least total Robinson–Foulds distance to the source trees relates to a binary tree that agrees with as many source-tree bipartitions as possible.

**Robinson–Foulds supertree.** Let $\mathcal{T}$ be a finite set of unrooted source trees (polytomies allowed) with leafsets $L(t) \subseteq S = \bigcup_{t \in \mathcal{T}} L(t)$. Deleting an edge of a tree $T$ splits its leafset $L(T)$ into two sets $A$ and $B$, the bipartition $[A, B]$. Every unrooted tree $T$ is determined by its set $\mathrm{Bip}(T)$ of bipartitions, and for trees on the same leafset the Robinson–Foulds distance is $\mathrm{RF}(T, T') = |\mathrm{Bip}(T) \,\triangle\, \mathrm{Bip}(T')|$, the number of bipartitions in one tree but not the other ($\triangle$ is the symmetric difference). For nested leafsets $L(t) \subseteq L(T)$ set $\mathrm{RF}(T, t) = \mathrm{RF}(T|_{L(t)}, t)$, where $T|_Q$ is the restriction of $T$ to $Q$ with degree-two nodes suppressed. A binary tree $T$ on $S$ minimizing

$$\mathrm{RF}(T, \mathcal{T}) = \sum_{t \in \mathcal{T}} \mathrm{RF}(T, t)$$

is a **Robinson–Foulds supertree**.

**Bipartition support.** A bipartition $[A', B']$ of a source tree $t$ with leafset $S'$ supports $T$ if $T$ has a bipartition $[A, B]$ with $A' = S' \cap A$ and $B' = S' \cap B$. The bipartition support of $\mathcal{T}$ for $T$ is the total number of source-tree bipartitions that support $T$.

**Proposition.** A binary tree on $S$ with maximum bipartition support from $\mathcal{T}$ is a Robinson–Foulds supertree.

## Depends on

- [Robinson–Foulds distance](../splits-compatibility-ultrametrics-and-upgma/rf-dist.md)

## Proof depends on

- [Robinson–Foulds distance](../splits-compatibility-ultrametrics-and-upgma/rf-dist.md)

## Expansion

The proposition holds because a fixed source tree $t$ restricted to a binary $T$ has $\mathrm{RF}(T, t) = |\mathrm{Bip}(T|_{L(t)})| + |\mathrm{Bip}(t)| - 2\,|\text{shared}|$, and the first two terms do not depend on which binary $T$ is chosen, so minimizing distance is maximizing the number of shared, that is supporting, bipartitions.

## Sources

- P. Vachaspati, T. Warnow, "FastRFS: fast and accurate Robinson-Foulds Supertrees using constrained exact optimization", Bioinformatics 33 (2017), Section 2.1, Observation 1, <https://doi.org/10.1093/bioinformatics/btw600> (PMC5870905).
