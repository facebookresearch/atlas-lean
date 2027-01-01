# Goldreich–Ron: property testing in bounded-degree graphs

Goldreich and Ron introduced the bounded-degree model of graph property testing and showed that connectivity, $k$-edge-connectivity and cycle-freeness can be tested with a number of queries depending only on the proximity parameter and the degree bound, not on the number of vertices.

**Theorem (Goldreich and Ron, 2002).** Fix a degree bound $d \ge 1$. In the bounded-degree model, a graph on $[n]$, $n \ge 1$, of maximum degree at most $d$ is accessed by queries $(v, i)$, $v \in [n]$, $1 \le i \le d$, returning the $i$-th neighbour of $v$ or a symbol meaning that $v$ has fewer than $i$ neighbours. A graph $G$ is *$\varepsilon$-far* from a property $\Pi$ (a set of graphs closed under isomorphism) if $|E(G) \,\triangle\, E(G')| \gt \varepsilon d n$ for every graph $G'$ on $[n]$ of maximum degree at most $d$ that lies in $\Pi$; if there is no such $G'$, every graph on $[n]$ is $\varepsilon$-far from $\Pi$. A *tester* with proximity parameter $\varepsilon$ accepts every member of $\Pi$ and rejects every $\varepsilon$-far graph, each with probability at least $2/3$. Then for every $\varepsilon \in (0, 1]$: (a) connectivity has a tester, for every $d \ge 2$; (b) for every fixed $k \ge 2$ and every $d \ge k$, $k$-edge-connectivity has a tester; (c) for every $d \ge 2$, cycle-freeness has a tester. In each case the number of queries of the tester depends only on $\varepsilon$ and $d$ (and $k$ in (b)), not on $n$. For bipartiteness, in contrast, $\Omega(\sqrt{n})$ queries are necessary for every fixed $d \ge 3$ and every sufficiently small fixed $\varepsilon$; this lower bound is stated on its own page, [Square-root query lower bound for bounded-degree bipartiteness testing](goldreich-ron-bipartiteness-testing-lower-bound.md), and is not restated here (for $d = 1$ every graph of maximum degree $1$ is bipartite and testing is trivial).

## Expansion

For connectivity: if $G$ has maximum degree at most $d \ge 2$ and is $\varepsilon$-far from connected, then $G$ has a number of connected components that is at least a constant times $\varepsilon d n$, because components can be joined by a bounded number of edge modifications each while keeping the degree bound. Hence a constant fraction of these components have at most $O(1/(\varepsilon d))$ vertices, and a vertex sampled uniformly at random lies in such a small component with probability $\Omega(\varepsilon d)$. The tester samples $O(1/(\varepsilon d))$ vertices and explores the component of each by breadth-first search up to $O(1/(\varepsilon d))$ vertices, rejecting if it finds a whole component with fewer than $n$ vertices; this never rejects a connected graph. For $k$-edge-connectivity the same scheme searches for small vertex sets with fewer than $k$ edges leaving them, using structural results on the number of such small sets in graphs far from $k$-edge-connected. For cycle-freeness the tester estimates the numbers of vertices, edges and connected components by sampling (a graph is a forest exactly when its number of edges equals its number of vertices minus its number of components), which gives a tester with two-sided error. For $k$-edge-connectivity first reject impossible sizes, for example $n\le k$ or odd $n$ when $k=d$ is odd: in the latter case every vertex would have odd degree $d$.

Key unstated prerequisites needed before this node is ready for formalization:

- The bounded-degree model, its incidence-list queries and the distance convention with denominator $dn$, including the convention for properties with no member of the given size and degree bound.
- The counting lemma for graphs far from connected: many components, a constant fraction of them small.
- Structural bounds on small sets with few outgoing edges in graphs far from $k$-edge-connected.
- Estimation of the number of connected components by sampling bounded breadth-first searches.

## Depends on

- [Bounded-degree graph property testing model](bounded-degree-graph-property-testing-model.md)

## Proof depends on

- [Bounded-degree graph property testing model](bounded-degree-graph-property-testing-model.md)

## Sources

- O. Goldreich and D. Ron, “Property Testing in Bounded Degree Graphs”, *Algorithmica* 32(2) (2002), 302–343, [doi:10.1007/s00453-001-0078-7](https://doi.org/10.1007/s00453-001-0078-7) (main results: the bounded-degree model and the testers for connectivity, $k$-edge-connectivity and cycle-freeness with query complexity independent of $n$).
