# Tarjan–Vishkin: parallel biconnectivity and the Euler tour technique

Tarjan and Vishkin showed that the biconnected components of a graph with $n$ vertices and $m$ edges can be computed in $O(\log n)$ time with $O(n + m)$ processors on a CRCW PRAM, reducing biconnectivity to connectivity of a sparse auxiliary graph built with the Euler tour technique.

**Theorem (Tarjan and Vishkin, 1985).** Let $G = (V, E)$ be a finite simple undirected graph with $n = |V| \ge 1$ and $m = |E|$. Two edges are *biconnected* if they are equal or lie on a common simple cycle; this is an equivalence relation on $E$ whose classes are the *blocks* (biconnected components) of $G$ as edge sets. A bridge forms a block by itself, isolated vertices belong to no block (they are treated separately as trivial components), and the articulation points are the vertices incident to edges of at least two blocks. (a) Fix a spanning forest $T$ of $G$, root each tree, number the vertices in preorder (identifying each vertex with its number), let $p(v)$ be the parent and $\mathrm{nd}(v)$ the number of descendants of $v$ including $v$, so that the descendants of $v$ are $v, \dots, v + \mathrm{nd}(v) - 1$. Let $\mathrm{low}(v)$ and $\mathrm{high}(v)$ be the minimum and maximum of the numbers of all descendants of $v$ and of all vertices joined by a non-tree edge to a descendant of $v$; if no such non-tree edge exists, $\mathrm{low}(v) = v$ and $\mathrm{high}(v) = v + \mathrm{nd}(v) - 1$. The auxiliary graph $G''$ has vertex set $E$ and the following edges: (R1) for each non-tree edge $\{v, w\}$ with $v \lt w$ and $v + \mathrm{nd}(v) \le w$ (so neither endpoint is an ancestor of the other), join $(p(v), v)$ and $(p(w), w)$; (R2) for each tree edge $(v, w)$ with $v = p(w)$ and $v$ not a root, join $(p(v), v)$ and $(v, w)$ if $\mathrm{low}(w) \lt v$ or $\mathrm{high}(w) \ge v + \mathrm{nd}(v)$; (R3) for each non-tree edge $\{v, w\}$ with $v \lt w$, join $\{v, w\}$ and $(p(w), w)$. Then $G''$ has $m$ vertices and at most $2m$ edges, and two edges of $G$ lie in the same block if and only if they lie in the same connected component of $G''$. (b) Consequently, on the arbitrary-write CRCW PRAM the blocks and articulation points of $G$ can be computed deterministically in $O(\log n)$ time (for $n \ge 2$) with $O(n + m)$ processors.

## Expansion

The auxiliary graph is sparse: each non-tree edge contributes one edge by (R3) and at most one by (R1), and each tree edge at most one by (R2), so it is not necessary (and would be correct by the fundamental cycle property, but too expensive) to join a tree edge to every non-tree edge leaving the subtree below it. The rules capture the fundamental cycles. (R2) merges the tree edge into $v$ with the tree edge into its child $w$ exactly when some non-tree edge leaves the subtree of $w$ to a vertex outside the subtree of $v$, which is decided by comparing $\mathrm{low}(w)$ and $\mathrm{high}(w)$ with the preorder interval $[v, v + \mathrm{nd}(v) - 1]$ of $v$. (R3) always joins a non-tree edge $\{v, w\}$, $v \lt w$, to the tree edge $(p(w), w)$ entering its larger endpoint $w$, which is never a root. If $v$ is an ancestor of $w$, the fundamental cycle consists of $\{v, w\}$ and the tree path from $v$ down to $w$; for every vertex $u$ strictly between $v$ and $w$ on this path, with child $u'$ towards $w$, the descendant $w$ of $u'$ has the non-tree neighbour $v \lt u$, so $\mathrm{low}(u') \lt u$ and (R2) joins $(p(u), u)$ with $(u, u')$; hence all tree edges of the path, including the top edge leaving $v$, fall into the class of $(p(w), w)$, while the tree edge entering $v$ is not joined by this cycle (in the path $1$–$2$–$3$–$4$ with chord $\{2, 4\}$ the bridge $\{1, 2\}$ stays a separate block). If $v$ and $w$ are incomparable, (R1) additionally joins $(p(v), v)$ with $(p(w), w)$, and (R2) merges each of the two tree paths from the lowest common ancestor down to $v$ and to $w$: on the path to $w$ via $\mathrm{low}(u') \le v \lt u$, and on the path to $v$ via $\mathrm{high}(u') \ge w \ge u + \mathrm{nd}(u)$, because in preorder the whole subtree containing $v$ below the common ancestor precedes the one containing $w$. Conversely, every joined pair lies on a common simple cycle, which gives the equivalence with the blocks. No rule joins edges of different components of $G$, so working with a spanning forest handles disconnected inputs.

The algorithm: compute a spanning forest with the Shiloach–Vishkin connectivity algorithm; root each tree and compute preorder numbers and $\mathrm{nd}$ by ranking an Euler tour of the doubled tree (prefix sums over entry and exit markers); compute for every vertex the minimum and maximum over itself and its non-tree neighbours, then $\mathrm{low}$ and $\mathrm{high}$ as minima and maxima over the preorder intervals of the subtrees, in $O(\log n)$ time; build $G''$ by (R1)–(R3); and compute its connected components, again with the Shiloach–Vishkin algorithm. Each step takes $O(\log n)$ time with $O(n + m)$ processors.

Key unstated prerequisites needed before this node is ready for formalization:

- Blocks as equivalence classes of edges under lying on a common simple cycle, with the conventions for bridges and isolated vertices.
- Preorder numbering, descendant counts and the values $\mathrm{low}$ and $\mathrm{high}$ of a rooted spanning forest, computed by Euler tours, list ranking and interval minima and maxima.
- The Tarjan–Vishkin lemma: blocks of $G$ coincide with the connected components of the auxiliary graph defined by (R1)–(R3).
- An $O(\log n)$-time, $O(n + m)$-processor CRCW connectivity algorithm, used both for the spanning forest and for the components of the auxiliary graph.

## Depends on

- [PRAM program step](../pram-steps-memory-access-legality-and-pointer-ju/pram-prog.md)

## Proof depends on

- [PRAM program step](../pram-steps-memory-access-legality-and-pointer-ju/pram-prog.md)
- [Shiloach–Vishkin: $O(\log n)$-time parallel connectivity](shiloach-vishkin-parallel-connectivity.md)
- [Euler tour](../../data-structures/disjoint-sets-and-dynamic-trees/euler-tour-tree/tour.md)
- [List ranking by pointer jumping](../list-ranking-by-pointer-jumping/list-ranks.md)

## Sources

- R. E. Tarjan and U. Vishkin, “An Efficient Parallel Biconnectivity Algorithm”, *SIAM Journal on Computing* 14(4) (1985), 862–874, [doi:10.1137/0214061](https://doi.org/10.1137/0214061) (main theorem: the auxiliary graph whose connected components are the blocks, with its rules (R1)–(R3), and the $O(\log n)$-time, $O(n+m)$-processor CRCW algorithm).
