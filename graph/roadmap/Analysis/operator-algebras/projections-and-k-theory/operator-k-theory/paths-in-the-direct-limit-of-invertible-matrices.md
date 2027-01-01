# Paths in the direct limit topology on stable invertible matrices

Let $C$ be a unital complex C-star algebra, and let $\mathrm{GL}_\infty(C) = \bigcup_{n \ge 1} \mathrm{GL}_n(C)$ be the group of
[stable invertible matrices](stable-path-relation-on-invertible-matrices.md), where each $\mathrm{GL}_n(C)$ has the norm topology. Give
$\mathrm{GL}_\infty(C)$ the **direct limit topology**: a subset $W$ is open exactly when $W \cap \mathrm{GL}_n(C)$ is open in $\mathrm{GL}_n(C)$ for every $n$.

1. Every $\mathrm{GL}_n(C)$ is a closed subset of $\mathrm{GL}_\infty(C)$, and the subspace topology on it is the norm topology.
2. Every compact subset of $\mathrm{GL}_\infty(C)$ is contained in $\mathrm{GL}_n(C)$ for some $n$.
3. The continuous maps $[0, 1] \to \mathrm{GL}_\infty(C)$ are exactly the norm-continuous maps $[0, 1] \to \mathrm{GL}_n(C)$ for some $n$, followed by the
   inclusion.

Consequently $u, v \in \mathrm{GL}_\infty(C)$ are stably path-equivalent exactly when a path in $\mathrm{GL}_\infty(C)$ joins them, and
$\mathrm{GL}_\infty(C)_0$ is the path component of $1$.

## Depends on

- [Stable invertible matrices and finite-stage paths](stable-path-relation-on-invertible-matrices.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Compact space](../../../../Topology/topological-spaces/compact-space.md)

## Proof depends on

- [Zero Extend Star Alg Hom isometry](../../matrices-over-c-star-algebras/padding/zero-extend-star-alg-hom-isometry.md)
- [Filtered closed-embedding colimits](../../../../Topology/categorical-topology/is-closed-embedding-of-filtered-of-is-cl.md)
- [The continuous image of a compact space is compact](../../../../Topology/compactness/compact-image.md)
- [A closed subset of a compact space is compact](../../../../Topology/compactness/closed-subset-compact.md)

## Sources

- N. E. Steenrod, *A convenient category of topological spaces*, Michigan Mathematical Journal 14 (1967), for compact subsets of
  filtered unions (not read; unverified).
- The application to the groups $\mathrm{GL}_n(C)$ is derived here.
