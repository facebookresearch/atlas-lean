# Reverse DFS finishing order is a topological order exactly for acyclic graphs

Let the
vertex type have decidable equality and a hash function, and let $G$ be a finite directed graph
given by a duplicate-free list of all its vertices and, for each vertex, an ordered list of its
out-neighbours, possibly with repeated entries. Let $\pi$ be the whole-graph decreasing finish order
of $G$: the list of all vertices of $G$ in decreasing order of finishing time of the left-first
depth-first search of $G$ whose roots are all vertices of $G$, tried in the order of the vertex
list, the out-neighbours of each vertex being tried in the order of its adjacency list; both orders
are arbitrary. Then $\pi$ is a topological order of $G$, that is, it lists every vertex of $G$
exactly once and, for every edge $u \to v$ of $G$, $u$ occurs strictly before $v$ in $\pi$, if and
only if $G$ is acyclic, that is, $G$ has no directed cycle, a self-loop counting as a cycle of
length one. In particular, $G$ is acyclic if and only if it has a topological order.

## Sources

- T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, "Introduction to Algorithms", 3rd ed., MIT Press, 2009.
- R. E. Tarjan, "Depth-First Search and Linear Graph Algorithms", SIAM Journal on Computing 1(2), 1972.
