# Soteros-Sumners-Whittington Entanglement of Lattice Graph Embeddings

For a fixed graph type, all but exponentially few large embeddings in the cubic lattice contain a locally knotted arc; for graph types in which every edge lies on a cycle, all but exponentially few embeddings therefore contain a knotted cycle.

Let $\tau$ be a finite connected graph, possibly with multiple edges and loops, whose vertices have degree at most $6$ and none has degree $2$, and which contains at least one cycle. An embedding of $\tau$ of size $n$ in the cubic lattice $\mathbb{Z}^3$ is a subgraph of $\mathbb{Z}^3$ with $n$ edges that is homeomorphic to $\tau$; let $t_n(\tau)$ be the number of such embeddings counted up to translation, and let $\kappa$ be the connective constant of self-avoiding walks in $\mathbb{Z}^3$. An embedding $\Gamma$ contains a knotted arc if there is a tame closed $3$-ball $B \subset \mathbb{R}^3$ such that $B \cap \Gamma$ is a single arc meeting $\partial B$ exactly in its two endpoints and the pair $(B, B \cap \Gamma)$ is a knotted ball-arc pair. Let $a_n(\tau)$ count embeddings of size $n$ with no knotted arc, and let $u_n(\tau)$ count embeddings of size $n$ in which every cycle is an unknot.

**Theorem.** (a) $\lim_{n \to \infty} \frac{1}{n} \log t_n(\tau) = \kappa$, the limit being taken over the sizes $n$ for which $t_n(\tau) > 0$.

(b) $\limsup_{n \to \infty} \frac{1}{n} \log a_n(\tau) < \kappa$.

(c) If moreover every edge of $\tau$ lies on a cycle, then $u_n(\tau) \le a_n(\tau)$ for all $n$, so $\limsup_{n \to \infty} \frac{1}{n} \log u_n(\tau) < \kappa$ and $u_n(\tau)/t_n(\tau) \to 0$ exponentially fast.

## Context

The theorem extends the polygon knotting theorem from ring polymers to branched and polycyclic macromolecules such as theta-shaped and multicyclic polymers, showing that self-entanglement is generic for large lattice models of any such topology.

## Depends on

None.

## Proof depends on

- [Sumners-Whittington Theorem: Long Lattice Polygons Are Knotted](sumners-whittington-polygon-knotting.md)

## Expansion

For (a), embeddings of $\tau$ are assembled from self-avoiding walks joined at branch vertices, giving upper bounds by products of walk counts and lower bounds by concatenating polygons and walks into prescribed shapes, so the growth rate equals that of walks. For (b), one proves a version of Kesten's pattern theorem for embeddings of $\tau$: a fixed lattice pattern that ties a trefoil arc inside a small cube occurs in all but exponentially few embeddings, as in the polygon case, and an embedding containing it has a knotted arc. For (c), if a knotted arc lies on an edge that belongs to a cycle $Z$, then $Z$ is a connected sum of a nontrivial knot with another knot and is therefore knotted, so embeddings with all cycles unknotted have no knotted arc. Prerequisites are walk and polygon counting estimates with concatenation, the pattern theorem for graph embeddings, the identification of the trefoil pattern as a knotted ball-arc pair, and additivity of knot genus under connected sum.

## Sources

- [C. E. Soteros, D. W. Sumners, S. G. Whittington, Entanglement complexity of graphs in Z^3, Mathematical Proceedings of the Cambridge Philosophical Society 111 (1992) 75-91](https://doi.org/10.1017/S0305004100075174)
