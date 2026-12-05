# Factor-critical graphs and the Gallai–Edmonds partition

A finite graph is factor-critical when deleting any single vertex leaves a graph with a perfect matching, and the Gallai–Edmonds partition splits the vertices of any finite graph into exposed-possible vertices, their neighborhood, and the remaining core.

Let $G = (V, E)$ be a finite simple undirected graph.

1. $G$ is **factor-critical** (or **hypomatchable**) if $V$ is nonempty and for every $v \in V$, the vertex-deleted graph $G - v$ has a perfect matching. Every factor-critical graph has an odd number of vertices (in particular, a single isolated vertex $K_1$ and every odd cycle $C_{2k+1}$ are factor-critical).
2. The **Gallai–Edmonds partition** of $V$ is the triple $(D(G), A(G), C(G))$ defined by:
   - $D(G) \subseteq V$: the set of vertices left exposed by at least one maximum matching of $G$,
   - $A(G) = N_G(D(G)) \setminus D(G)$: the vertices outside $D(G)$ adjacent to at least one vertex in $D(G)$,
   - $C(G) = V \setminus (D(G) \cup A(G))$.

The three sets $D(G)$, $A(G)$, and $C(G)$ are pairwise disjoint and partition $V$, and by construction there are no edges between $D(G)$ and $C(G)$.

## Depends on

- [Matching Num](../endpoint-deletion-in-matchings/matching-num.md)

## Proof depends on

None.

## Sources

- L. Lovász and M. D. Plummer, *Matching Theory*, Annals of Discrete Mathematics 29, North-Holland, 1986 (reprinted AMS Chelsea, 2009), §3.2, pp. 93–98, <https://doi.org/10.1090/chel/367>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. A, Algorithms and Combinatorics 24, Springer, 2003, Ch. 24 (§24.4), <https://link.springer.com/book/9783540443896>
