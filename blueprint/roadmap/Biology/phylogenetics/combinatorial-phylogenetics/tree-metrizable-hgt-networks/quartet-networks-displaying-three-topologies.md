# Quartet networks displaying three topologies

This page concerns HGT networks on four leaves. It asks which patterns of transfers between the leaf arcs of such a network make it display all three unrooted quartet trees.

A *tree* on a set $Y$ is a rooted binary phylogenetic tree. It is a rooted acyclic digraph whose root has out-degree $2$, whose leaves (in-degree $1$, out-degree $0$) are labelled bijectively by $Y$, and whose other vertices have in-degree $1$ and out-degree $2$.

An *HGT network* on $X$ is a rooted acyclic digraph with a root of out-degree $2$, leaves labelled by $X$, tree vertices (in-degree $1$, out-degree $2$) and reticulation vertices (in-degree $2$, out-degree $1$). Its arcs split into tree arcs, forming an *underlying tree* $T_N$, and reticulation (transfer) arcs between arcs of $T_N$. Each reticulation arc ends at a reticulation vertex, each reticulation vertex has exactly one incoming reticulation arc, and every interior vertex has at least one outgoing tree arc. Transfers are time-consistent: there is a time function $t\colon V\to\mathbb R$ with $t(u)<t(v)$ for every tree arc $(u,v)$ and $t(u)=t(v)$ for every reticulation arc $(u,v)$. All networks below are HGT networks.

To get a tree on $X$ *displayed* by $N$, delete one of the two incoming arcs at each reticulation vertex of $N$. Then delete any unlabelled leaves so formed, and suppress every vertex other than the root that has in-degree $1$ and out-degree $1$. Deleting all reticulation arcs gives $T_N$, which is therefore displayed.

For four leaves $a,b,c,d$ there are three unrooted binary trees on $\{a,b,c,d\}$, the *quartet topologies* $ab|cd$, $ac|bd$ and $ad|bc$. Here $ab|cd$ is the tree in which the path from $a$ to $b$ and the path from $c$ to $d$ do not meet. A tree has topology $ab|cd$ when the unrooted tree obtained by suppressing its root is $ab|cd$. A network on $\{x_1,x_2,x_3,x_4\}$ has *underlying quartet* $x_1x_2|x_3x_4$ when $T_N$ has topology $x_1x_2|x_3x_4$. Then $x_3,x_4$ are the leaves on the other side from $x_1$ and from $x_2$, and $x_1,x_2$ are the leaves on the other side from $x_3$ and from $x_4$.

Two arcs $a_1,a_2$ of $T_N$ are *HGT-connected*, written $a_1-a_2$, if both are subdivided and a reticulation arc joins the subdivision vertices, in either direction. A leaf is HGT-connected to another leaf when their pendant (leaf) arcs, the arcs of $T_N$ ending at them, are HGT-connected. This is written, for instance, $x_1$–$x_3$.

**Theorem.** A network on $\{x_1,x_2,x_3,x_4\}$ with underlying quartet $x_1x_2|x_3x_4$ displays all three quartet topologies iff some leaf is HGT-connected to both leaves on the other side (e.g. $x_1$–$x_3$ and $x_1$–$x_4$).

## Sources

- M. Hendriksen, A. Francis, "Tree-metrizable HGT networks", arXiv:1908.08647 (2019), Theorem 6.2, <https://doi.org/10.48550/arXiv.1908.08647>.
