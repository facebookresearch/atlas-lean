# The Hungarian method with vertex potentials and Dijkstra's method

This node covers the refinement of the [Hungarian method](hungarian-method-for-maximum-weight-bipartite-matching.md) for rational weights $w : E \to \mathbb{Q}$, in which a vertex potential $p : V \to \mathbb{Q}$ is carried through the augmentations so that every arc of the auxiliary directed graph has nonnegative reduced length; each shortest augmenting path can then be found by Dijkstra's method instead of the Bellman–Ford method. Schrijver states, without proof, that this gives an $O(|V|(|E| + |V| \log |V|))$ algorithm for a maximum-weight matching in a bipartite graph $G = (V, E)$. This counts arithmetic operations, comparisons and bookkeeping steps at unit cost each. It is not a bound on bit time for arbitrary rational input. For the $n \times n$ assignment problem, with $|V| = 2n$ and $|E| = n^2$, that bound is $O(n^3)$.

## Expansion

A sound expansion specifies the following and links their statements, each for rational weights (rational lengths suffice for rational shortest-distance updates).

- Fixed endpoints: reduced lengths $l(a) + p(\text{tail}) - p(\text{head})$ change the length of every path between two fixed vertices by the same amount, but need not do so for different free endpoints. The algorithm therefore adds a source joined by arcs of length $0$ to the uncovered vertices of $U$ and a sink joined from the uncovered vertices of $W$, or states an equivalent correction, and searches for a shortest source–sink path.
- The initial potential, and the update of $p$ after each augmentation by the shortest distances from the source, with a finite value for every vertex the source does not reach.
- The invariant: after the update, every arc of the auxiliary graph has nonnegative reduced length, the arcs of the shortest path become tight, and the arcs reversed by the augmentation keep nonnegative reduced length; from a source that proves it.
- Dijkstra's method with Fibonacci heaps: a shortest $s$–$t$ path for nonnegative rational lengths in $O(|A| + |V| \log |V|)$ steps, with arithmetic and bookkeeping at unit cost (Schrijver, §1.2, Corollary 1.8a), stated on a page for rational lengths.
- The resulting bound and its $O(n^3)$ case for the assignment problem.

## Depends on

- [The Hungarian method for maximum-weight bipartite matching](hungarian-method-for-maximum-weight-bipartite-matching.md): the method being refined.

## Proof depends on

- [The Hungarian method for maximum-weight bipartite matching](hungarian-method-for-maximum-weight-bipartite-matching.md): correctness of the shortest-augmenting-path iteration.
- Dijkstra's method with Fibonacci heaps for nonnegative rational lengths, the per-augmentation bound (Expansion, fourth item); the word-RAM page for natural-number weights does not give it.
- [Reweighting by a price function shifts every distance by the endpoint prices and preserves cycle weights](../../shortest-paths/near-linear-negative-weight-sssp/price-function-distance-shift.md): distances under reduced lengths.

## Related topics

- [An exact implementation of the Hungarian method on rational costs](exact-hungarian-method-on-rational-costs.md): a dense $O(n^3)$ implementation with row and column potentials.
- [The assignment problem as a maximum-weight bipartite matching problem](assignment-problem-as-maximum-weight-matching.md): the reduction behind the $O(n^3)$ case.

## Sources

- A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, CWI and University of Amsterdam, version of 23 March 2017, <https://homepages.cwi.nl/~lex/files/dict.pdf>, §3.5, remark after Theorem 3.6, p. 48 (potentials and Dijkstra's method, stated without proof); §1.2, Corollary 1.8a, p. 12. The $O(n^3)$ case is the arithmetic of the bound with $|V| = 2n$ and $|E| = n^2$.
