# Björklund's theorem: $O^*(1.657^n)$ randomized algorithm for undirected Hamiltonicity

Undirected Hamiltonian Cycle can be decided strictly faster than the classical $O^*(2^n)$ dynamic-programming and inclusion–exclusion bound, in randomized time $O^*(1.657^n)$ using determinant sums over fields of characteristic $2$.

**Theorem (Björklund, 2010/2014).** Given an undirected graph $G = (V, E)$ on $n$ vertices, there exists a Monte Carlo randomized algorithm (with one-sided error: no false positives, failure probability at most $1/2$) that decides whether $G$ contains a Hamiltonian cycle in time

$$
O^*\!\left(1.657^n\right)
$$

and polynomial space (where $O^*(\cdot)$ suppresses factors polynomial in $n$). For bipartite graphs, the same algebraic technique achieves time $O^*(2^{n/2}) = O^*(1.415^n)$.

## Depends on

- [Graph with a Hamiltonian cycle](../../../GraphTheory/paths-cycles-connectivity/hamiltonian-cycles/has-hamiltonian-cycle.md)

## Proof depends on

None.

## Expansion

Formalize labeled cycle covers of $G$, the determinant polynomial over a finite field $\mathbb{F}_{2^k}$ of characteristic $2$ (if the determinant is symmetric, reversing a cycle of length at least $3$ pairs up the covers that contain one, and Hamiltonian cycles would cancel as well; so distinguish a root vertex and give the two orientations of an edge at the root independent entries. Covers with a cycle that avoids the root then cancel in pairs, by reversing the first such cycle with the labels staying on their edges. The labels are needed for cycles of length $2$: reversal alone fixes such a cycle, but its two arcs exchange their different labels. Only Hamiltonian cycles remain), and the bipartite determinant-sum algorithm running in $O^*(2^{n/2})$ time. For general undirected graphs, construct Björklund's vertex-bipartition / partial-edge-contraction decomposition: make $n$ even first (for odd $n$, replace $G$ by the graphs that subdivide one edge at a fixed vertex: $G$ has a Hamiltonian cycle if and only if one of them has), choose a random balanced bipartition $V = V_1 \sqcup V_2$, and use a directed graph on $V_1$ whose arcs, in both directions, are the paths of $G$ through $V_2$, each labeled by its set of internal vertices, and the edges of $G$ inside $V_1$. For a Hamiltonian cycle that uses $j$ edges inside $V_1$, introduce $j$ extra labels, one for each such edge; let $L_j$ be the set of these labels. Sum determinants over subsets of the label set $V_2 \sqcup L_j$ using Schwartz–Zippel polynomial identity testing over $\mathbb{F}_{2^k}$ ($2^k > 4n^2$), and optimize the cutoff on $j$ against the number of independent bipartitions needed, to yield running time $O^*(1.657^n)$.

## Sources

- A. Björklund, "Determinant sums for undirected Hamiltonicity", *SIAM Journal on Computing* 43(1) (2014), 280–299 (conference version: *FOCS 2010*, 173–182).
