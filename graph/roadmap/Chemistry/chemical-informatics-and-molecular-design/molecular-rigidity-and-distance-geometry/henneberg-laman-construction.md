# Henneberg Inductive Construction of Laman Graphs

Every graph that is generically minimally rigid in the plane can be built from a single edge by Henneberg vertex additions and edge splits, and both moves preserve generic minimal rigidity.

Let $G=(V,E)$ be a finite simple graph. A Henneberg type I move (0-extension) adds a new vertex $z$ and two edges $zu$, $zv$ with $u\neq v$ existing vertices. A Henneberg type II move (1-extension) deletes an existing edge $uv$ and adds a new vertex $z$ with three edges $zu$, $zv$, $zw$, where $w\notin\{u,v\}$ is an existing vertex. Generic minimal rigidity in $\mathbb{R}^2$ is as in the Geiringer-Laman theorem: $G$ is rigid at a generic placement and $G-e$ is not, for every $e\in E$.

**Theorem.**

1. If $G$ is generically minimally rigid in $\mathbb{R}^2$, then so is every graph obtained from $G$ by a type I or a type II move.
2. A graph with at least two vertices is generically minimally rigid in $\mathbb{R}^2$ if and only if it can be obtained from $K_2$ by a finite sequence of type I and type II moves.

## Context

Henneberg's inductive moves give constructive certificates of planar rigidity and are the standard tool for building isostatic frameworks and for inductive proofs throughout combinatorial rigidity, including the global-rigidity results used for unique molecular realizations.

## Depends on

None.

## Proof depends on

- [Geiringer-Laman Theorem on Generic Planar Rigidity](laman-generic-planar-rigidity.md)
- [Asimow-Roth Theorem on Rigidity of Generic Frameworks](asimow-roth-generic-rigidity.md)

## Expansion

For part 1, a type I move with $z$ placed off the line through $p(u),p(v)$ adds two rows independent of the old ones and of each other, while for a type II move one first places $z$ on the line through $p(u),p(v)$, where the rows of $zu$ and $zv$ span the old row of $uv$ and the row of $zw$ is independent, and then uses lower semicontinuity of rank to pass to generic placements; Asimow-Roth converts infinitesimal to generic rigidity. Part 2 needs the converse: a graph satisfying the Laman count has a vertex of degree $2$ or $3$, deleting a degree-$2$ vertex keeps the count, and for a degree-$3$ vertex with neighbors $u,v,w$ some pair, say $u,v$, is non-adjacent and lies in no tight set, so deleting $z$ and adding $uv$ keeps the count; the Geiringer-Laman theorem identifies the count with generic minimal rigidity. Needed sub-lemmas: the degree bound from $|E|=2|V|-3$, the union-intersection lemma for tight sets, and the rank computations for both moves.

## Sources

- [B. Jackson, T. Jordan, Connected rigidity matroids and unique realizations of graphs, Journal of Combinatorial Theory Series B 94 (2005) 1-29](https://doi.org/10.1016/j.jctb.2004.11.002)
