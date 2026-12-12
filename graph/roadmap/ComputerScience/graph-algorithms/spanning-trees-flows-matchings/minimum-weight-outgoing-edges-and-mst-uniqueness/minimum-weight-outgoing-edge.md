# Minimum-weight outgoing edges of a vertex set

Let $G$ be a simple graph on a finite vertex set, with a real weight $w(e)$ on each of its unordered edges $e$; weights may be negative or tied. For a vertex set $S$, an edge $e$ of $G$ is a **minimum-weight outgoing edge** of $S$ if

- $G$ is connected,
- $e$ has exactly one endpoint in $S$, and
- $w(e) \le w(e')$ for every edge $e'$ of $G$ with exactly one endpoint in $S$.

Every tied minimizer qualifies. Neither the empty set nor the whole vertex set has an outgoing edge, so a vertex set with a minimum-weight outgoing edge is nonempty and proper. The definition applies to arbitrary vertex sets, not only to fragments of a minimum spanning tree. [In terms of endpoints](is-minimum-outgoing-edge-mk-iff.md), an edge $uv$ is a minimum-weight outgoing edge of $S$ exactly when $G$ is connected, exactly one of $u$ and $v$ lies in $S$, and $w(uv) \le w(ab)$ for every edge $ab$ with $a \in S$ and $b \notin S$.

## Remarks

The source's claims beyond the statement above. The source also uses minimum spanning trees, spanning trees of $G$ of least total weight; [a graph on the vertex set of $G$ is a minimum spanning tree exactly when it is a tree contained in $G$ whose edge sum is no larger than that of every other tree contained in $G$](is-minimum-spanning-tree-iff.md).

## Sources

- R. G. Gallager, P. A. Humblet and P. M. Spira, "A Distributed Algorithm for Minimum-Weight Spanning Trees", ACM Transactions on Programming Languages and Systems 5(1), 1983.
- R. E. Tarjan, "Data Structures and Network Algorithms", SIAM, 1983.
