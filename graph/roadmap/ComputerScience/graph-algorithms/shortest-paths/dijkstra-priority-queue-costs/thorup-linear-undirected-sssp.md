# Thorup's theorem: deterministic linear-time single-source shortest paths in undirected graphs

In undirected graphs with nonnegative integer edge weights, the single-source shortest-path problem can be solved deterministically in linear time on the word RAM, bypassing the $\Omega(n \log n)$ comparison-sorting bottleneck of Dijkstra's algorithm.

**Theorem (Thorup, 1999).** Let $G = (V, E, w)$ be an undirected graph with $n$ vertices, $m$ edges, and nonnegative integer edge weights fitting in a $w$-bit machine word, and let $s \in V$ be a source vertex. Then a deterministic algorithm on the word RAM (using standard arithmetic and bitwise operations) computes exact shortest-path distances $d_G(s, v)$ for all $v \in V$ in worst-case time $O(m + n)$.

## Depends on

- [Dijkstra's algorithm with a Fibonacci heap in O(m + n log n) word-RAM time](dijkstra-fibonacci-heap-word-ram.md)

## Proof depends on

- [Dijkstra's algorithm with a Fibonacci heap in O(m + n log n) word-RAM time](dijkstra-fibonacci-heap-word-ram.md)

## Expansion

Formalize the component hierarchy (connected components of subgraphs $G_i$ restricted to edges of weight $< 2^i$) and prove the Thorup visiting criterion: if $v$ lies in a component $C$ of $G_i$ with no unvisited vertex outside $C$ closer than $d(v)$ modulo $2^i$-buckets, then $v$ can be settled out of exact global sorted order whenever its tentative distance lies in the current minimum bucket of width $2^i$. Combine linear-time construction of the component hierarchy (via Gabow–Tarjan linear-time static union-find or Fredman–Willard MST on word-RAM integer weights) with atomic heaps to execute the recursive bucket traversal in $O(m + n)$ total time.

## Sources

- M. Thorup, "Undirected single-source shortest paths with positive integer weights in linear time", *Journal of the ACM* 46(3) (1999), 362–394 (conference version: *FOCS 1997*, 12–21).
