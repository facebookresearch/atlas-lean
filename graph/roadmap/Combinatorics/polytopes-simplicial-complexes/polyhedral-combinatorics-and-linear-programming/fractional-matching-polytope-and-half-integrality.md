# Fractional matching polytope and Balinski's half-integrality theorem

Every extreme point of the degree-1 fractional matching polytope of a finite simple graph has coordinates in $\{0, 1/2, 1\}$, with the half-integral edges forming vertex-disjoint odd cycles, and the polytope is integral if and only if the graph is bipartite.

Let $G = (V, E)$ be a finite simple undirected graph. The **degree-1 fractional matching polytope** of $G$ is

$$
P_{\mathrm{deg}}(G) = \left\{ x \in \mathbb{R}_{\ge 0}^E : \sum_{e \in \delta(v)} x_e \le 1 \text{ for all } v \in V \right\},
$$

where $\delta(v)$ is the set of edges incident to $v$. Clearly the integral matching polytope satisfies $P_{\mathrm{match}}(G) \subseteq P_{\mathrm{deg}}(G)$.

1. (**Balinski's half-integrality theorem**) Every extreme point $x$ of $P_{\mathrm{deg}}(G)$ satisfies $x_e \in \{0, \tfrac{1}{2}, 1\}$ for every $e \in E$, and the edges $E_{1/2} = \{ e \in E : x_e = \tfrac{1}{2} \}$ induce a vertex-disjoint union of odd cycles in $G$.
2. (**Bipartite integrality characterization**) $P_{\mathrm{deg}}(G) = P_{\mathrm{match}}(G)$ if and only if $G$ is bipartite.

## Proof idea

For (1), let $x$ be an extreme point of $P_{\mathrm{deg}}(G)$ and let $F = \{ e \in E : 0 < x_e < 1 \}$ be its fractional support. If $F$ contained an even cycle, a maximal path between two vertices with slack degree constraints, or two odd cycles sharing a vertex or joined by a path, perturbing $x$ alternately by $\pm \varepsilon$ (and $\pm 2\varepsilon$ on the connecting path between two odd cycles) would express $x$ as the midpoint of two distinct points of $P_{\mathrm{deg}}(G)$, contradicting extremality. Thus every connected component of $F$ is an isolated odd cycle on which all vertex degree inequalities are tight, forcing $x_e = 1/2$ on every edge of $F$. For (2), if $G$ is bipartite then its unsigned incidence matrix is totally unimodular, so every vertex of $P_{\mathrm{deg}}(G)$ is integral by Hoffman–Kruskal (and also no odd cycle exists in (1)). Conversely, if $G$ has an odd cycle $C$, assigning $1/2$ on $E(C)$ and $0$ elsewhere gives a point of $P_{\mathrm{deg}}(G)$ violating the odd-set inequality $x(E(C)) \le (|C| - 1)/2$.

## Depends on

- [Matching polytope](../../../GraphTheory/matchings-and-flows/matching-polytope/matching-polytope.md)
- [Incidence vector of a subgraph's edges](../../../GraphTheory/matchings-and-flows/matching-polytope/edge-incidence.md)
- [Basic feasible points are the extreme points](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/basic-feasible-solutions/is-basic-pt-iff-mem-extreme-points.md)

## Proof depends on

- [Total unimodularity of directed and bipartite incidence matrices](bipartite-and-directed-incidence-total-unimodularity.md)
- [Hoffman–Kruskal characterization of total unimodularity](hoffman-kruskal-characterization.md)
- [Basic feasible points are the extreme points](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/basic-feasible-solutions/is-basic-pt-iff-mem-extreme-points.md)

## Sources

- M. L. Balinski, "Integer programming: methods, uses, computation", *Management Science* 12(3) (1965), 253–313, Theorem 2, <https://doi.org/10.1287/mnsc.12.3.253>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. A, Algorithms and Combinatorics 24, Springer, 2003, Ch. 30 (§30.3), <https://link.springer.com/book/9783540443896>
