# Tree-metrizability of caterpillar networks

This page concerns caterpillar networks. These are HGT networks in which every transfer runs from the leaf arc of a leaf of a caterpillar tree to the leaf arc of its last leaf. The page asks on which trees such a network can carry a tree metric.

A *tree metric* on $X$ is a distance realized by path lengths in a weighted tree. By Buneman's four-point condition, $d$ is a tree metric iff for all $x_1,x_2,x_3,x_4\in X$ two of the sums $d(x_1,x_2)+d(x_3,x_4)$, $d(x_1,x_3)+d(x_2,x_4)$, $d(x_1,x_4)+d(x_2,x_3)$ are equal and at least the third.

A *tree* on a set $Y$ is a rooted binary phylogenetic tree. It is a rooted acyclic digraph whose root has out-degree $2$, whose leaves (in-degree $1$, out-degree $0$) are labelled bijectively by $Y$, and whose other vertices have in-degree $1$ and out-degree $2$.

An *HGT network* on $X$ is a rooted acyclic digraph with a root of out-degree $2$, leaves labelled by $X$, tree vertices (in-degree $1$, out-degree $2$) and reticulation vertices (in-degree $2$, out-degree $1$). Its arcs split into tree arcs, forming an *underlying tree* $T_N$, and reticulation (transfer) arcs between arcs of $T_N$. Each reticulation arc ends at a reticulation vertex, each reticulation vertex has exactly one incoming reticulation arc, and every interior vertex has at least one outgoing tree arc. Transfers are time-consistent: there is a time function $t\colon V\to\mathbb R$ with $t(u)<t(v)$ for every tree arc $(u,v)$ and $t(u)=t(v)$ for every reticulation arc $(u,v)$.

To get a tree on $X$ *displayed* by $N$, delete one of the two incoming arcs at each reticulation vertex of $N$. Then delete any unlabelled leaves so formed, and suppress every vertex other than the root that has in-degree $1$ and out-degree $1$. Deleting all reticulation arcs gives $T_N$, which is therefore displayed.

Given strictly positive weights on the tree arcs, $w\colon E_{T_N}\to\mathbb R_{>0}$, and reticulation probabilities in $(0,1)$, $\alpha\colon R(v)\to(0,1)$ with $\alpha(a)+\alpha(a')=1$ for the two arcs $a,a'$ into each reticulation vertex $v$, where $R(v)$ is the set of these two arcs, each choice $f$ of one arc $f(v)\in R(v)$ for every reticulation vertex $v$ gives a weighted displayed tree $T_f$. Each arc of $T_f$ is weighted by the sum of $w$ over the tree arcs of $N$ it contains, and $T_f$ occurs with probability $\beta_f=\prod_v\alpha(f(v))$. The resulting expected path-length distance is $d_N(x,y)=\sum_f\beta_f d_{T_f}(x,y)$, where $d_{T_f}(x,y)$ is the sum of the weights on the path from $x$ to $y$ in $T_f$. $N$ is *$T$-metrizable*, or *tree-metrizable on $T$*, if some choice of such weights and probabilities makes $d_N$ a tree metric of the unweighted tree $T$.

Two arcs of $T_N$ are *adjacent* if they are adjacent in the unrooted tree obtained from $T_N$ by suppressing the root. A reticulation arc is *non-trivial* if it joins two non-adjacent arcs of $T_N$. The *pendant arc* of a leaf is the arc of $T_N$ that ends at it. A reticulation arc runs *from* an arc $a_1$ *to* an arc $a_2$ of $T_N$ when both arcs are subdivided and the reticulation arc goes from the subdivision vertex of $a_1$ to that of $a_2$.

Two leaves that are children of the same vertex form a *cherry*, and a *caterpillar* tree is a tree with exactly one cherry. A *caterpillar network* on $n>3$ leaves has caterpillar underlying tree with leaves $x_1,\dots,x_n$ (unique cherry $x_1x_2$; drawn with each internal tree vertex the left child of its parent, and the leaves labelled from left to right). For each $1\le i<n-1$, it has a reticulation arc from the pendant arc of $x_i$ to that of $x_n$, attached to $x_n$ in order (from bottom to top as $i$ increases). It has $n-2$ non-trivial reticulations.

**Theorem.** Every caterpillar network is tree-metrizable on every tree it displays.

## Expansion

Since $d_N$ is a probability-weighted average of displayed-tree metrics, it is a tree metric exactly when the four-point condition survives the averaging on every quartet; parameters can then be tuned so that the averaged distances coincide with path lengths of one tree. In a caterpillar network every transfer ends on the pendant arc of $x_n$, so each displayed tree only moves $x_n$ along the caterpillar spine; with suitable probabilities the averaged position of $x_n$ realizes any of the displayed trees.

## Sources

- M. Hendriksen, A. Francis, "Tree-metrizable HGT networks", arXiv:1908.08647 (2019), Theorem 5.4, <https://doi.org/10.48550/arXiv.1908.08647>.
