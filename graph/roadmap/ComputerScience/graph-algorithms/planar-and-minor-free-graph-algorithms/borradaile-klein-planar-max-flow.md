# Borradaile–Klein O(n log n) directed planar maximum flow

Borradaile and Klein showed that a maximum $s$-$t$ flow in a directed planar graph with nonnegative capacities can be computed in $O(n \log n)$ time, by first removing clockwise residual cycles with a dual-distance circulation and then repeatedly saturating the leftmost residual path, maintained with dynamic trees.

**Theorem (Borradaile and Klein, 2009).** There is a deterministic algorithm that, given a directed plane graph $G$ with $n$ vertices and no parallel arcs, specified by a combinatorial embedding (the cyclic order of arcs around each vertex), so that $G$ has $O(n)$ arcs, nonnegative real arc capacities, and two distinct vertices $s$ and $t$, computes a maximum $s$-$t$ flow, given as a value on every arc, and a minimum $s$-$t$ cut, given as the vertex set of the source side, in $O(n \log n)$ time, counting additions, subtractions and comparisons of capacities at unit cost. If the input has $m$ arcs including parallel arcs, these are first merged by adding capacities, and the flow on a merged arc is split back among its parallel arcs greedily up to their capacities, in $O(m)$ additional time, giving total time $O(m + n \log n)$.

## Expansion

Arcs of capacity $0$ are deleted first. Conventions: every arc $a$ gives two darts, $a$ with capacity $c(a)$ and $\operatorname{rev}(a)$ with capacity $0$; a flow is antisymmetric, $f(\operatorname{rev}(d)) = -f(d)$, and a dart $d$ is residual when $f(d) < c(d)$. Preprocessing: designate a face with $t$ on its boundary as the infinite face $f_\infty$; in the dual graph, give each dart's dual the length $c(d)$ and compute shortest-path distances $\varphi$ from $f_\infty$ by Dijkstra's algorithm; set $\eta(d) = \varphi(f_L(d)) - \varphi(f_R(d))$ for the faces left and right of $d$. By the triangle inequality for dual distances, $\eta$ is a feasible circulation, and (the Khuller–Naor–Klein lemma) its residual graph $G_0$, with capacities $c - \eta$ and an arc reversed when it is saturated, has no clockwise cycles.

The main phase starts from the zero flow on $G_0$ and repeatedly saturates the leftmost residual $s$-to-$t$ path, implemented as a network-simplex-like method with a primal tree $T$ of leftmost paths to $t$ (built by right-first search) and the interdigitating dual tree $T^\ast$. Its invariants are that exactly one of each arc and its reverse lies in exactly one of $T$ and $T^\ast$, that $T^\ast$ is oriented towards $f_\infty$ with residual darts whose reverses are nonresidual, and that no clockwise simple cycle has all its non-tree darts residual; these use the absence of clockwise cycles in $G_0$. The key lemma, proved with unusable arcs, is that if an arc is used by an augmentation and later its reverse is used, the arc is never used again; consequently each arc is ejected from $T$ at most once and each reverse dart at most twice, so there are at most $3m'$ pivot steps for the $m' = O(n)$ arcs. Each pivot costs $O(\log n)$ with a dynamic tree for $T$ (path minimum and path add) and an Euler-tour tree for $T^\ast$. The final flow is $\eta$ plus the augmentations, and the source side of a minimum cut is the set of vertices reachable from $s$ by residual darts, found by a search in $O(n)$ time.

Key unstated prerequisites needed before this node is ready for formalization:

- Plane embeddings, darts, the dual graph, and the correspondence between circulations and face potentials.
- Shortest paths in the dual and the lemma that the dual-distance circulation leaves no clockwise residual cycle.
- The max-flow min-cut theorem and the augmenting-path characterization of maximum flows.
- The leftmost-path tree invariants and the bound of at most three ejections per arc–reverse pair.
- Dynamic trees with path-minimum and path-add, and Euler-tour trees, in logarithmic amortized time.

## Depends on

- [Planarity by forbidden minors](../../../GraphTheory/graph-coloring/part-01/four-color-theorem/is-planar.md)
- [Edmonds-Karp computes a maximum flow and a minimum cut](../spanning-trees-flows-matchings/edmonds-karp-algorithm/edmonds-karp-max-flow-min-cut.md)

## Proof depends on

- [Planarity by forbidden minors](../../../GraphTheory/graph-coloring/part-01/four-color-theorem/is-planar.md)
- [Edmonds-Karp computes a maximum flow and a minimum cut](../spanning-trees-flows-matchings/edmonds-karp-algorithm/edmonds-karp-max-flow-min-cut.md)
- [Dijkstra's algorithm with a Fibonacci heap in O(m + n log n) word-RAM time](../shortest-paths/dijkstra-priority-queue-costs/dijkstra-fibonacci-heap-word-ram.md)
- [Link-cut trees take logarithmic amortized time](../../data-structures/disjoint-sets-and-dynamic-trees/link-cut-tree/link-cut-trees-take-logarithmic-amortized-time.md)

## Sources

- G. Borradaile and P. Klein, "An $O(n \log n)$ algorithm for maximum $st$-flow in a directed planar graph", Journal of the ACM 56(2) (2009), Art. 9, 1–30, [https://doi.org/10.1145/1502793.1502798](https://doi.org/10.1145/1502793.1502798) (main theorem in the introduction; the dual-distance circulation that removes clockwise residual cycles, the leftmost-path implementation and its invariants in the algorithm section; the bound of at most $3m$ pivot steps and the unusable-arc lemmas in the analysis sections).
