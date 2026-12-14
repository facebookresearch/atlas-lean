# Alstrup–Holm–de Lichtenberg–Thorup: top trees

Alstrup, Holm, de Lichtenberg and Thorup introduced top trees, a hierarchical clustering of a dynamic forest into clusters with at most two boundary vertices, that maintains under link and cut, in logarithmic time per operation, any path or tree information that combines over clusters.

**Theorem (Alstrup–Holm–de Lichtenberg–Thorup, 2005).** Let $F$ be a forest on a fixed set of $n \ge 1$ vertices. For a tree $T$ of $F$ with a set $\partial T$ of at most two *external boundary vertices* (designated by the user), the boundary $\partial C$ of a connected subgraph $C$ of $T$ consists of the vertices of $C$ that lie in $\partial T$ or are incident to an edge of $T$ not in $C$; $C$ is a *cluster* if it has at least one edge and $|\partial C| \le 2$. A *top tree* over $(T, \partial T)$ is a binary tree whose nodes are clusters, whose leaves are the edges of $T$, whose root is $T$, and in which two sibling clusters share exactly one vertex and their parent is their union; a tree consisting of a single vertex has the empty top tree. The forest is changed by three operations, each with a precondition:

- $\mathrm{link}(v, w)$, for $v$ and $w$ in *different* trees, adds the edge $\{v, w\}$;
- $\mathrm{cut}(e)$, for an edge $e$ of $F$, removes it;
- $\mathrm{expose}(v, w)$, for $v$ and $w$ in the *same* tree $T$ (or with one or no argument), makes $v, w$ the external boundary vertices of $T$ and returns the root cluster of its top tree, or null for a singleton; $\mathrm{link}$ and $\mathrm{cut}$ reset the external boundary vertices of the trees they produce to the empty set.

The user stores information in clusters through four callbacks, $\mathrm{create}$ (a cluster consisting of one edge), $\mathrm{join}(A, B)$ (the union of two neighbouring root clusters), $\mathrm{split}$ and $\mathrm{destroy}$. Then there is a data structure maintaining top trees of height $O(\log n)$ for all trees of $F$, in linear space, such that each $\mathrm{link}$, $\mathrm{cut}$ or $\mathrm{expose}$ is carried out by $O(1)$ calls of $\mathrm{create}$ and $\mathrm{destroy}$ and $O(\log n)$ calls of $\mathrm{join}$ and $\mathrm{split}$, identified in $O(\log n)$ worst-case time (implementation by Frederickson's topology trees; a simpler implementation by Sleator–Tarjan trees gives the same bounds amortized). Consequently, if the information of a cluster is computed in $O(1)$ time from that of its two children and their boundary vertices, each operation takes $O(\log n)$ worst-case time; this covers, for instance, path lengths and path maxima between two exposed vertices and tree diameters. Moreover, given a user procedure $\mathrm{select}$ that, applied to a root cluster with children $A$ and $B$, chooses one of them in $O(1)$ time, and that chooses a child containing an edge of the exposed path whenever there are two external boundary vertices, a top-down *non-local search* on a nonempty top tree with $O(\log n)$ calls of $\mathrm{select}$, $\mathrm{join}$ and $\mathrm{split}$ returns the unique edge contained in all chosen clusters (on the path between the external boundary vertices if there are two). With positive edge weights this gives the center of the tree containing a vertex, and with positive edge and vertex weights its median, in $O(\log n)$ worst-case time per $\mathrm{link}$, $\mathrm{cut}$, weight change and query.

## Expansion

Top trees are an interface over a balanced hierarchical clustering. In the worst-case implementation, the forest is first reduced to bounded degree by ternarization, and Frederickson's topology trees of height $O(\log n)$ are maintained; a link, cut or expose changes only the $O(\log n)$ clusters containing the affected vertices, which are split top-down and rebuilt bottom-up by joins, and each changed cluster costs $O(1)$ callbacks. For non-local search, the procedure repeatedly restructures the top tree so that the two children of the current intersection of selected clusters become subsumed by different children of the root, calls $\mathrm{select}$ on that root, and continues in the chosen child; afterwards the tree is restored. For centers, $\mathrm{select}$ picks the child $A$ with $\mathrm{maxdist}(A, c) \ge \mathrm{maxdist}(B, c)$, where $c$ is the shared vertex, which contains all centers when edge weights are positive; medians use the analogous comparison of vertex-weight sums.

Key unstated prerequisites needed before this node is ready for formalization:

- Trees, clusters, boundary vertices and top trees as defined above, with the preconditions of link, cut and expose.
- Topology trees (or Sleator–Tarjan trees) as the underlying balanced hierarchy, ternarization to bounded degree, and the worst-case versus amortized implementations.
- The discipline of top-tree modifications (splits top-down, then forest update, then joins bottom-up) and the bound on changed clusters per operation.
- The non-local search theorem and the center and median selection lemmas, which need positive edge (and vertex) weights.

## Depends on

None.

## Proof depends on

- [Link-cut trees take logarithmic amortized time](link-cut-tree/link-cut-trees-take-logarithmic-amortized-time.md)

## Sources

- S. Alstrup, J. Holm, K. de Lichtenberg and M. Thorup, “Maintaining information in fully dynamic trees with top trees”, *ACM Transactions on Algorithms* 1(2) (2005), 243–264, [doi:10.1145/1103963.1103966](https://doi.org/10.1145/1103963.1103966) (Theorem 1 for top trees, Theorem 9 for non-local search, and the center and median theorems of Section 3, in the author version [https://arxiv.org/abs/cs/0310065](https://arxiv.org/abs/cs/0310065)).
