# Every set of phylogenetic trees is displayed by a tree-child network

Let
$X = \{0, \dots, n - 1\}$ with $n \ge 1$ and $\mathcal P$ a finite set of rooted phylogenetic
$X$-trees, not necessarily binary (rooted trees with leaf set $X$ in which every vertex other than a
leaf has at least two children), each given by its family of clusters, the sets of leaves below its
vertices: nonempty subsets of $X$, among them $X$ and every singleton, any two of them nested or
disjoint. Some tree-child network on $X$ displays every tree of $\mathcal P$. A phylogenetic network
on $X$ is a rooted acyclic digraph without parallel edges whose root has out-degree $2$, whose
leaves (the vertices of out-degree $0$) have in-degree $1$ and are labelled bijectively by $X$, and
whose other vertices have in-degree $1$ and out-degree $2$ or in-degree at least $2$ and out-degree
$1$; for $n = 1$ it is the single leaf. It is tree-child when every vertex with a child has a child
of in-degree $1$. It displays a tree $T$ with leaf set $X$ when some binary refinement of $T$ (a
rooted binary tree with leaf set $X$ of which every cluster of $T$ is a cluster) embeds in it, the
edges of the refinement going to directed paths without common edges and its leaves to the leaves
with the same labels.

## Sources

- [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the hybridisation number for a set of phylogenies* (Corollary 1.4)](<https://arxiv.org/abs/1712.04131v2>) (not read; unverified).
