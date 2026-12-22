# Thorup's theorem: deterministic linear-time single-source shortest paths in undirected graphs

In undirected graphs with positive integer edge weights, the single-source shortest-path problem can be solved deterministically in linear time on the word RAM, bypassing the $\Omega(n \log n)$ comparison-sorting bottleneck of Dijkstra's algorithm.

**Theorem (Thorup, 1999).** Let $G = (V, E, w)$ be an undirected graph with $n$ vertices, $m$ edges, and positive integer edge weights $w : E \to \{1, \dots, 2^\omega - 1\}$ fitting in an $\omega$-bit machine word with $\omega \ge \log_2 n$, and let $s \in V$ be a source vertex. Then a deterministic algorithm on the word RAM (with standard unit-time arithmetic and bitwise operations on $\omega$-bit words) computes exact shortest-path distances $d_G(s, v)$ for all $v \in V$ in worst-case time $O(m + n)$.

## Depends on

- [Weighted Dist](../../../../GraphTheory/paths-cycles-connectivity/walks-and-distances/weighted-distance/weighted-dist.md)

## Proof depends on

None.

## Expansion

Formalize the component hierarchy (connected components of subgraphs $G_i$ restricted to edges of weight $< 2^i$) and prove Thorup's visiting lemma (Thorup, 1999, Lemma 1): if $V$ is partitioned into subsets connected to one another only by edges of weight at least $\delta$, and $v$ minimizes the tentative distance $D$ within its subset while satisfying $D(v) \le \min_{u \text{ unvisited}} D(u) + \delta$, then $D(v) = d_G(s, v)$ is already exact and $v$ can be settled immediately. Combine linear-time construction of the component hierarchy (via Gabow–Tarjan static union-find and word-RAM integer MST) with atomic heaps to execute the recursive bucket traversal in $O(m + n)$ total time.

## Sources

- M. Thorup, "Undirected single-source shortest paths with positive integer weights in linear time", *Journal of the ACM* 46(3) (1999), 362–394 (conference version: *FOCS 1997*, 12–21).
