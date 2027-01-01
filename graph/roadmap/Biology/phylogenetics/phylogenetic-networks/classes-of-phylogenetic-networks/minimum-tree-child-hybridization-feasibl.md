# Yes-instances of MINIMUM TREE-CHILD HYBRIDISATION

For an instance with $n$ leaves, trees
$T_1, \dots, T_r$ given by lists of clusters (the sets of leaves below their vertices), and bound
$k$: some tree-child network $N$ on $X = \{0, \dots, n - 1\}$ displays every tree $T_i$ and has
$h(N) \le k$. A phylogenetic network on $X$ is a rooted acyclic digraph without parallel edges whose
root has out-degree $2$, whose leaves (the vertices of out-degree $0$) have in-degree $1$ and are
labelled bijectively by $X$, and whose other vertices have in-degree $1$ and out-degree $2$ or
in-degree at least $2$ and out-degree $1$; for $n = 1$ it is the single leaf. It is tree-child when
every vertex with a child has a child of in-degree $1$. It displays a tree $T$ with leaf set $X$
when some binary refinement of $T$ (a rooted binary tree with leaf set $X$ of which every cluster of
$T$ is a cluster) embeds in it, the edges of the refinement going to directed paths without common
edges and its leaves to the leaves with the same labels. Its hybridisation number is
$h(N) = \sum_{v \ne \rho} (d^-(v) - 1)$, where $\rho$ is its root and $d^-(v)$ the in-degree of a
vertex $v$.

## Sources

- [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the hybridisation number for a set of phylogenies* (§1)](<https://arxiv.org/abs/1712.04131v2>) (not read; unverified), where for $|X| = 1$ the single vertex is allowed in addition to the networks satisfying these conditions.
