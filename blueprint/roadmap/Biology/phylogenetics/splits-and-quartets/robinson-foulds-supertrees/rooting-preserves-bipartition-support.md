# Rooting preserves bipartition support

This page is about bipartition support from a set of unrooted source trees, measured on a rooted binary tree through its clades. It asks how this rooted notion of support compares with the support for the same tree once its root is forgotten.

Let $\mathcal{T}$ be a finite set of unrooted source trees (polytomies allowed) with leafsets $L(t) \subseteq S = \bigcup_{t \in \mathcal{T}} L(t)$. Deleting an edge of a tree splits its leafset into two sets $A$ and $B$, the bipartition $[A, B]$. For a tree $T$ and a subset $Q$ of its leafset, $T|_Q$ is the restriction of $T$ to $Q$ with degree-two nodes suppressed. A clade of a rooted tree is the set of all leaves below some node. Throughout, $[A', B']$ is a bipartition of a source tree $t \in \mathcal{T}$ with leafset $S'$.

For an unrooted tree $T$ on $S$, $[A', B']$ supports $T$ if $T$ has a bipartition $[A, B]$ with $A' = S' \cap A$ and $B' = S' \cap B$. The bipartition support of $\mathcal{T}$ for a tree is the total number of source-tree bipartitions that support it. The unrooted version of a rooted tree $T$ is the unrooted tree obtained by ignoring the root of $T$ and suppressing it when it has degree two.

**Proposition.** For a rooted binary tree $T$ on $S$, say $[A', B']$ supports $T$ if $T|_{S'}$ has $A'$ or $B'$ as a clade; the support of $\mathcal{T}$ for $T$ then equals its support for the unrooted version of $T$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Rooting does not change which bipartitions are displayed, which gives the proposition.

## Sources

- P. Vachaspati, T. Warnow, "FastRFS: fast and accurate Robinson-Foulds Supertrees using constrained exact optimization", Bioinformatics 33 (2017), Section 2.1, Observation 2, <https://doi.org/10.1093/bioinformatics/btw600> (PMC5870905).
