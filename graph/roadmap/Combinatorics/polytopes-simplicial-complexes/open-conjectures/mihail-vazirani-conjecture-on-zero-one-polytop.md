# Mihail–Vazirani conjecture on edge expansion of 0/1-polytopes

For every $n \ge 1$ and every 0/1-polytope $P \subseteq \mathbb{R}^n$ with at least two vertices, the Mihail–Vazirani conjecture asserts that the vertex-edge graph of $P$ has edge expansion at least $1$. Is it true that this bound holds for every such $P$?

Let $n \ge 1$ and let $V \subseteq \{0,1\}^n$ with $|V| \ge 2$. The 0/1-polytope $P = \operatorname{conv}(V)$ has exactly $V$ as its vertex set, because every point of $\{0,1\}^n$ is a vertex of the cube $[0,1]^n$ and hence of any polytope inside the cube that contains it. Let $G(P)$ be the graph on $V$ whose edges are the pairs $\{u,w\}$ such that the segment $[u,w]$ is a one-dimensional face of $P$. For $S \subseteq V$ write $E(S, V \setminus S)$ for the set of edges of $G(P)$ with exactly one endpoint in $S$, and set

$$
h(G(P)) = \min\left\{ \frac{|E(S, V\setminus S)|}{|S|} : S \subseteq V,\ 1 \le |S| \le \frac{|V|}{2} \right\}.
$$

**Conjecture (Mihail–Vazirani).** For every $n \ge 1$ and every $V \subseteq \{0,1\}^n$ with $|V| \ge 2$,

$$
h(G(\operatorname{conv} V)) \ge 1 .
$$

Boundary cases: the condition $|V| \ge 2$ makes the minimum range over a nonempty family of sets; for $|V| = 2$ the polytope is a segment and $h = 1$; for the full cube $V = \{0,1\}^n$ the bound is attained by a coordinate cut $S = \{x : x_1 = 0\}$, so the constant $1$ cannot be raised.

## Depends on

- [Vertex sets of $d$-polytopes](../../../Geometry/convex-geometry/convex-bodies/hanner-polytopes/projectively-unique-polytopes/is-polytope-vertex-set.md)

## Proof depends on

None.

## What would settle it

A proof that every 0/1-polytope graph satisfies $|E(S, V\setminus S)| \ge |S|$ for all $S$ with $1 \le |S| \le |V|/2$ settles it positively. An explicit set $V \subseteq \{0,1\}^n$ together with a set $S$ of at most half of its points having fewer than $|S|$ edges of $G(\operatorname{conv} V)$ leaving it refutes it. A positive answer gives polynomial bounds on the mixing time of the natural random walk on the vertices of such polytopes, which is the motivation recorded in the cited sources.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. The conjecture is proved for the base polytopes of balanced matroids by Feder and Mihail, and for the base polytopes of all matroids by Anari, Liu, Oveis Gharan and Vinzant. Kaibel's survey records the conjecture and further special classes of 0/1-polytopes for which expansion bounds are known.

## Sources

- V. Kaibel, "On the expansion of graphs of 0/1-polytopes", in *The Sharpest Cut* (SIAM, 2004), https://doi.org/10.1137/1.9780898718805.ch13; preprint arXiv:math/0112146v1.
- T. Feder and M. Mihail, "Balanced matroids", Proceedings of the 24th ACM Symposium on Theory of Computing (1992), https://doi.org/10.1145/129712.129716.
- N. Anari, K. Liu, S. Oveis Gharan and C. Vinzant, "Log-concave polynomials II: high-dimensional walks and an FPRAS for counting bases of a matroid", *Annals of Mathematics* 199 (2024); arXiv:1811.01816v2.
