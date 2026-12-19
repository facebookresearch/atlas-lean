# Lee-Streinu Pebble Game Theorem for Sparse Graph Matroids

For integers $k\ge 1$ and $0\le\ell<2k$, the $(k,\ell)$-pebble game recognizes exactly the $(k,\ell)$-sparse multigraphs and extracts a basis of the associated sparsity matroid; the case $(2,3)$ decides generic planar rigidity.

Fix integers $k\ge 1$ and $0\le\ell<2k$. Let $G=(V,E)$ be a finite multigraph (parallel edges allowed, loops allowed). For $F\subseteq E$ let $V(F)$ be the set of vertices incident to $F$. $G$ is $(k,\ell)$-sparse if $|F|\le k|V(F)|-\ell$ for every nonempty $F\subseteq E$, and $(k,\ell)$-tight if moreover $|E|=k|V|-\ell$; when $\ell\ge k$ this forbids loops.

The pebble game keeps a directed graph $H$ on $V$, initially without edges, and $k$ pebbles on each vertex. A pebble may slide from $w$ to $u$ along an edge of $H$ directed from $u$ to $w$, reversing that edge. An edge $uv$ of $G$ (with $u=v$ for a loop) is accepted if, after slides, at least $\ell+1$ pebbles lie on $\{u,v\}$; one pebble is then removed from $u$ (or $v$) and the edge is added to $H$ directed out of that vertex. Otherwise the edge is rejected. Throughout, each vertex carries $k$ minus its out-degree pebbles.

**Theorem.**

1. Processing the edges of $G$ in any order, the accepted edges form a maximal $(k,\ell)$-sparse subset of $E$. Hence $G$ is $(k,\ell)$-sparse if and only if every edge is accepted, and $(k,\ell)$-tight if and only if every edge is accepted and exactly $\ell$ pebbles remain.
2. An edge is rejected exactly when its endpoints lie in a vertex set spanning a $(k,\ell)$-tight subgraph of the accepted edges.
3. The $(k,\ell)$-sparse subsets of $E$ are the independent sets of a matroid on $E$.
4. For $(k,\ell)=(2,3)$ and $G$ simple with $|V|\ge 2$, the accepted edges form a basis of the generic planar rigidity matroid, so $G$ is generically rigid in the plane if and only if $2|V|-3$ edges are accepted; with tight components maintained this is the quadratic-time Jacobs-Hendrickson algorithm.

## Context

The pebble game is the standard algorithm for rigid-cluster decomposition and rigidity percolation in network glasses and proteins. It turns sparsity counts into an efficient augmenting-path procedure.

## Depends on

- [Geiringer-Laman Theorem on Generic Planar Rigidity](laman-generic-planar-rigidity.md)

## Proof depends on

- [Geiringer-Laman Theorem on Generic Planar Rigidity](laman-generic-planar-rigidity.md)

## Expansion

The invariant that pebbles plus out-degree equal $k$ at each vertex shows that for any vertex set $X$ the accepted edges spanned by $X$ number $k|X|$ minus the pebbles on $X$ minus the out-edges leaving $X$; since an accepted edge requires $\ell+1$ pebbles, every set spanning accepted edges keeps at least $\ell$ pebbles, which gives sparsity. Conversely, if $\ell+1$ pebbles cannot be gathered on $\{u,v\}$, the set of vertices reachable from $u$ and $v$ in $H$ has no further pebbles and spans a tight subgraph containing $u,v$, so adding $uv$ violates sparsity. The matroid property follows from the closure of tight sets under union and intersection when they overlap appropriately, valid for $0\le\ell<2k$. Part 4 combines this with the Geiringer-Laman theorem. Needed sub-lemmas: the pebble-count invariant, reachability-based pebble collection, the union-intersection lemma for tight sets, and the matroid exchange axiom from submodularity.

## Sources

- [A. Lee, I. Streinu, Pebble game algorithms and sparse graphs, Discrete Mathematics 308 (2008) 1425-1437](https://doi.org/10.1016/j.disc.2007.07.104)
- [D. J. Jacobs, B. Hendrickson, An algorithm for two-dimensional rigidity percolation: the pebble game, Journal of Computational Physics 137 (1997) 346-365](https://doi.org/10.1006/jcph.1997.5809)
