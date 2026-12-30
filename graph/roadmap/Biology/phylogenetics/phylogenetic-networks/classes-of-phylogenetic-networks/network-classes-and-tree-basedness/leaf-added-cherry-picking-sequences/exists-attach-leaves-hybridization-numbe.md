# Few auxiliary leaves turn the hybridisation number into a tree-child one

Let
$X = \{0, \dots, n - 1\}$ with $n \ge 1$ and $\mathcal P$ a finite set of rooted phylogenetic
$X$-trees, not necessarily binary (rooted trees with leaf set $X$ in which every vertex other than a
leaf has at least two children), each given by its family of clusters, the sets of leaves below its
vertices: nonempty subsets of $X$, among them $X$ and every singleton, any two of them nested or
disjoint. A phylogenetic network on a set $Y$ is a rooted acyclic digraph without parallel edges
whose root has out-degree $2$, whose leaves (the vertices of out-degree $0$) have in-degree $1$ and
are labelled bijectively by $Y$, and whose other vertices have in-degree $1$ and out-degree $2$ or
in-degree at least $2$ and out-degree $1$; for $|Y| = 1$ it is the single leaf. It is tree-child
when every vertex with a child has a child of in-degree $1$. It displays a tree $T$ with leaf set
$Y$ when some binary refinement of $T$ (a rooted binary tree with leaf set $Y$ of which every
cluster of $T$ is a cluster) embeds in it, the edges of the refinement going to directed paths
without common edges and its leaves to the leaves with the same labels. Its hybridisation number is
$h(N) = \sum_{v \ne \rho} (d^-(v) - 1)$, where $\rho$ is its root and $d^-(v)$ the in-degree of a
vertex $v$. For a finite set $\mathcal Q$ of rooted phylogenetic trees with leaf set $Y$, let
$h(\mathcal Q)$ and $h_{\mathrm{tc}}(\mathcal Q)$ be the least values of $h(N)$ over the
phylogenetic networks and over the tree-child networks $N$ on $Y$ that display every tree of
$\mathcal Q$.

Then $h(\mathcal P)$ and $h_{\mathrm{tc}}(\mathcal P)$ exist, and there are an
$m \le h_{\mathrm{tc}}(\mathcal P)$ and a set $\mathcal P_Z$ of trees obtained from $\mathcal P$ by
attaching the elements of the set $Z = \{n, \dots, n + m - 1\}$ of auxiliary leaves in turn to each
tree, where a new leaf $z$ is attached to a tree by choosing a cluster $A$ and adding $z$ to the
clusters strictly containing $A$, together with the new clusters $A \cup \{z\}$ and $\{z\}$, or,
when $|A| \ge 2$, adding $z$ to the clusters containing $A$, together with the new cluster $\{z\}$,
such that the least value $h_{\mathrm{tc}}(\mathcal P_Z)$ over the tree-child networks on $X \cup Z$
exists and

$$h(\mathcal P) = h_{\mathrm{tc}}(\mathcal P_Z).$$

## Sources

- [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the hybridisation number for a set of phylogenies* (Theorem 4.2)](<https://arxiv.org/abs/1712.04131v2>) (not read; unverified), which states it for a set $Z$ of $|Z| \le h_{\mathrm{tc}}(\mathcal P)$ auxiliary leaves.
