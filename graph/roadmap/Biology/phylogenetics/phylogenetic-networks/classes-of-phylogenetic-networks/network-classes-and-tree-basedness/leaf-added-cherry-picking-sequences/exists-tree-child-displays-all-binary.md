# Some tree-child network displays all binary phylogenetic trees

For every $n \ge 2$ there is
a tree-child network on $X = \{0, \dots, n - 1\}$ that displays every rooted binary phylogenetic
$X$-tree. A phylogenetic network on $X$ is a rooted acyclic digraph without parallel edges whose
root has out-degree $2$, whose leaves (the vertices of out-degree $0$) have in-degree $1$ and are
labelled bijectively by $X$, and whose other vertices have in-degree $1$ and out-degree $2$ or
in-degree at least $2$ and out-degree $1$. It is tree-child when every vertex with a child has a
child of in-degree $1$. It displays a rooted binary tree with leaf set $X$, given by a planar
drawing, when the tree embeds in it, its edges going to directed paths without common edges and its
leaves to the leaves with the same labels.

## Sources

- [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the hybridisation number for a set of phylogenies* (Theorem 1.3)](<https://arxiv.org/abs/1712.04131v2>) (not read; unverified), which proves it for the universal network $U_n$ constructed there.
