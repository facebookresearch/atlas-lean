# The tree-child hybridisation number is the least weight of a cherry-picking sequence

Let
$X = \{0, \dots, n - 1\}$ with $n \ge 2$ and $\mathcal P$ a nonempty finite set of rooted
phylogenetic $X$-trees, not necessarily binary (rooted trees with leaf set $X$ in which every vertex
other than a leaf has at least two children), each given by its family of clusters, the sets of
leaves below its vertices: nonempty subsets of $X$, among them $X$ and every singleton, any two of
them nested or disjoint. A phylogenetic network on $X$ is a rooted acyclic digraph without parallel
edges whose root has out-degree $2$, whose leaves (the vertices of out-degree $0$) have in-degree
$1$ and are labelled bijectively by $X$, and whose other vertices have in-degree $1$ and out-degree
$2$ or in-degree at least $2$ and out-degree $1$. It is tree-child when every vertex with a child
has a child of in-degree $1$. It displays a tree $T$ with leaf set $X$ when some binary refinement
of $T$ (a rooted binary tree with leaf set $X$ of which every cluster of $T$ is a cluster) embeds in
it, the edges of the refinement going to directed paths without common edges and its leaves to the
leaves with the same labels. Its hybridisation number is $h(N) = \sum_{v \ne \rho} (d^-(v) - 1)$,
where $\rho$ is its root and $d^-(v)$ the in-degree of a vertex $v$. A cherry-picking sequence of
$\mathcal P$ is a sequence $(x_1, y_1), \dots, (x_s, y_s), (x_{s+1}, -)$ with entries in $X$ and
$x_i \ne y_j$ for all $1 \le i < j \le s$ such that cherry picking the pairs in this order from each
tree of $\mathcal P$ leaves the family whose only cluster is $\{x_{s+1}\}$, where cherry picking
$(x, y)$ replaces a tree by the family of the nonempty sets $C \setminus \{x\}$ for its clusters $C$
when $\{x, y\}$ is a cherry (two distinct elements $x$ and $y$ whose singletons are clusters, every
other cluster containing both or neither), and does nothing otherwise; its weight is $s + 1 - |X|$.

Then the least value $h_{\mathrm{tc}}(\mathcal P)$ of $h(N)$ over the tree-child networks $N$ on $X$
that display every tree of $\mathcal P$ and the least weight $s(\mathcal P)$ of a cherry-picking
sequence of $\mathcal P$ both exist, and

$$h_{\mathrm{tc}}(\mathcal P) = s(\mathcal P).$$

## Sources

- [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the hybridisation number for a set of phylogenies* (Theorem 2.1)](<https://arxiv.org/abs/1712.04131v2>) (not read; unverified).
