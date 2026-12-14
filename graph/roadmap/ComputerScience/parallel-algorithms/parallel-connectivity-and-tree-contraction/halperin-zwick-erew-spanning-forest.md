# Halperin–Zwick: optimal randomized EREW PRAM algorithms for spanning forests

Halperin and Zwick showed that a spanning forest, and hence the connected components, of a graph with $n$ vertices and $m$ edges can be computed by a randomized exclusive-read exclusive-write PRAM algorithm in $O(\log n)$ time with $O((m + n)/\log n)$ processors with high probability, so with linear work.

**Theorem (Halperin and Zwick, 2001).** There is a randomized algorithm for the EREW PRAM (no two processors read or write the same memory cell in the same step) with the following property. Given an undirected graph with $n \ge 2$ vertices and $m$ edges, represented by adjacency lists, it computes a spanning forest of the graph (a set of edges forming a spanning tree of every connected component), and for every fixed constant $c > 0$ it can be run so that it finishes within $O(\log n)$ time using $O((m + n)/\log n)$ processors with probability at least $1 - n^{-c}$, the constant in the time bound depending on $c$. In particular its total work, time multiplied by processors, is $O(m + n)$.

## Expansion

The algorithm combines random sampling of edges and contraction of trees grown around randomly chosen vertices with a careful scheduling of processors: in each phase, vertices with many neighbours are contracted quickly using sampled edges, and low-degree vertices are processed by bounded-depth explorations, so that the number of active vertices and edges shrinks geometrically while concurrent memory accesses are avoided by load-balanced copying of data. A probabilistic analysis bounds the running time of all phases together by $O(\log n)$ with probability at least $1 - n^{-c}$, and the number of processors is kept at $O((m + n)/\log n)$ by processor reallocation between phases.

Key unstated prerequisites needed before this node is ready for formalization:

- The EREW PRAM model and its rule excluding concurrent reads and writes.
- Random sampling and contraction techniques for graph connectivity, and the geometric shrinking of active vertices and edges.
- Load balancing and processor allocation on the EREW PRAM.

## Depends on

- [EREW legality of a PRAM step](../pram-steps-memory-access-legality-and-pointer-ju/erew.md)
- [PRAM program step](../pram-steps-memory-access-legality-and-pointer-ju/pram-prog.md)

## Proof depends on

- [EREW legality of a PRAM step](../pram-steps-memory-access-legality-and-pointer-ju/erew.md)

## Sources

- S. Halperin and U. Zwick, “Optimal Randomized EREW PRAM Algorithms for Finding Spanning Forests”, *Journal of Algorithms* 39(1) (2001), 1–46, [doi:10.1006/jagm.2000.1146](https://doi.org/10.1006/jagm.2000.1146) (main theorem: spanning forests in $O(\log n)$ time with $O((m+n)/\log n)$ processors with high probability on the EREW PRAM).
