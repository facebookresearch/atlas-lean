# Hybridisation numbers of the tree-child networks displaying a set of trees

Let
$X = \{0, \dots, n - 1\}$ and $\mathcal P$ a finite set of rooted phylogenetic $X$-trees, not
necessarily binary (rooted trees with leaf set $X$ in which every vertex other than a leaf has at
least two children), each given by its family of clusters, the sets of leaves below its vertices:
nonempty subsets of $X$, among them $X$ and every singleton, any two of them nested or disjoint. A
phylogenetic network on $X$ is a rooted acyclic digraph without parallel edges whose root has
out-degree $2$, whose leaves (the vertices of out-degree $0$) have in-degree $1$ and are labelled
bijectively by $X$, and whose other vertices have in-degree $1$ and out-degree $2$ or in-degree at
least $2$ and out-degree $1$; for $n = 1$ it is the single leaf. It is tree-child when every vertex
with a child has a child of in-degree $1$. It displays a tree $T$ with leaf set $X$ when some binary
refinement of $T$ (a rooted binary tree with leaf set $X$ of which every cluster of $T$ is a
cluster) embeds in it, the edges of the refinement going to directed paths without common edges and
its leaves to the leaves with the same labels. Its hybridisation number is
$h(N) = \sum_{v \ne \rho} (d^-(v) - 1)$, where $\rho$ is its root and $d^-(v)$ the in-degree of a
vertex $v$.

This is the set of the hybridisation numbers $h(N)$ of the tree-child networks $N$ on $X$ that
display every tree of $\mathcal P$; its least element, when there is one, is
$h_{\mathrm{tc}}(\mathcal P)$.

## Sources

- [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the hybridisation number for a set of phylogenies* (§1)](<https://arxiv.org/abs/1712.04131v2>) (not read; unverified), where for $|X| = 1$ the single vertex is allowed in addition to the networks satisfying these conditions.
