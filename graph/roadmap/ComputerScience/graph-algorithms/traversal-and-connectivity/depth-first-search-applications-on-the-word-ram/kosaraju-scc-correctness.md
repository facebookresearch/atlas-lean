# Kosaraju's algorithm computes the strongly connected components in condensation order

Let the vertices have decidable equality and be hashable, with a Boolean equality test that
agrees with equality, and let $G$ be a directed adjacency graph. Kosaraju's algorithm
(`kosarajuSCCs`) computes the decreasing finish order $\pi$ of the left-first depth-first search
of $G$ whose roots are the vertices in the vertex order of $G$, then runs the left-first
depth-first search of the transpose graph $G^{\mathsf{T}}$ whose roots are the vertices in the
order $\pi$, a root already visited starting no new search, and returns the discovery order of
that search split before each vertex it discovers without a parent: one block for each tree of
its depth-first forest, in the order in which the trees are grown, each block listing the vertices
of its tree in discovery order. Let $C_0, \dots, C_{k-1}$ be the blocks returned. Then:

* they form an SCC partition of $G$: every block is nonempty and contains no vertex twice, blocks
  at different positions are disjoint, every vertex of $G$ lies in some block, two vertices lie
  in a common block exactly when they are strongly connected (each is reachable from the other),
  and for every vertex $m$ of a block $C_i$, the vertices strongly connected to $m$ are exactly
  those of $C_i$;
* their condensation is acyclic: if some vertex of $C_i$ reaches some vertex of $C_j$ and some
  vertex of $C_j$ reaches some vertex of $C_i$, then $C_i = C_j$;
* they are listed in a topological order of the condensation: if $G$ has an edge from a vertex
  of $C_i$ to a vertex of $C_j$, then $i \le j$.

## Sources

- M. Sharir, "A strong-connectivity algorithm and its applications in data flow analysis", *Computers & Mathematics with Applications* 7(1) (1981), 67–72.
- T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*, 3rd ed., MIT Press (2009), Section 22.5.
