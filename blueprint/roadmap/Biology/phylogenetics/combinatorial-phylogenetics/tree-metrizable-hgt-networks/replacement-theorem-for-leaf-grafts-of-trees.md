# Replacement theorem for leaf-grafts of trees

This page concerns grafting a tree onto a leaf of an HGT network. It asks how this operation affects whether the network can carry a tree metric, that is, whether some choice of parameters makes its expected path-length distance a tree metric.

A *tree metric* on $X$ is a distance realized by path lengths in a weighted tree. By Buneman's four-point condition, $d$ is a tree metric iff for all $x_1,x_2,x_3,x_4\in X$ two of the sums $d(x_1,x_2)+d(x_3,x_4)$, $d(x_1,x_3)+d(x_2,x_4)$, $d(x_1,x_4)+d(x_2,x_3)$ are equal and at least the third.

A *tree* on a set $Y$ is a rooted binary phylogenetic tree. It is a rooted acyclic digraph whose root has out-degree $2$, whose leaves (in-degree $1$, out-degree $0$) are labelled bijectively by $Y$, and whose other vertices have in-degree $1$ and out-degree $2$.

An *HGT network* on $X$ is a rooted acyclic digraph with a root of out-degree $2$, leaves labelled by $X$, tree vertices (in-degree $1$, out-degree $2$) and reticulation vertices (in-degree $2$, out-degree $1$). Its arcs split into tree arcs, forming an *underlying tree* $T_N$, and reticulation (transfer) arcs between arcs of $T_N$. Each reticulation arc ends at a reticulation vertex, each reticulation vertex has exactly one incoming reticulation arc, and every interior vertex has at least one outgoing tree arc. Transfers are time-consistent: there is a time function $t\colon V\to\mathbb R$ with $t(u)<t(v)$ for every tree arc $(u,v)$ and $t(u)=t(v)$ for every reticulation arc $(u,v)$. All networks below are HGT networks.

To get a tree on $X$ *displayed* by $N$, delete one of the two incoming arcs at each reticulation vertex of $N$. Then delete any unlabelled leaves so formed, and suppress every vertex other than the root that has in-degree $1$ and out-degree $1$. Deleting all reticulation arcs gives $T_N$, which is therefore displayed.

Given strictly positive weights on the tree arcs, $w\colon E_{T_N}\to\mathbb R_{>0}$, and reticulation probabilities in $(0,1)$, $\alpha\colon R(v)\to(0,1)$ with $\alpha(a)+\alpha(a')=1$ for the two arcs $a,a'$ into each reticulation vertex $v$, where $R(v)$ is the set of these two arcs, each choice $f$ of one arc $f(v)\in R(v)$ for every reticulation vertex $v$ gives a weighted displayed tree $T_f$. Each arc of $T_f$ is weighted by the sum of $w$ over the tree arcs of $N$ it contains, and $T_f$ occurs with probability $\beta_f=\prod_v\alpha(f(v))$. The resulting expected path-length distance is $d_N(x,y)=\sum_f\beta_f d_{T_f}(x,y)$, where $d_{T_f}(x,y)$ is the sum of the weights on the path from $x$ to $y$ in $T_f$. $N$ is *$T$-metrizable* if some choice of such weights and probabilities makes $d_N$ a tree metric of the unweighted tree $T$, and *tree-metrizable* if it is $T$-metrizable for some tree $T$.

Let $N$ be an HGT network on $X$, let $\ell$ be a leaf of $N$, and let $T$ be a tree on a set $Y$. The *leaf-graft* $N\#_\ell T$ is the HGT network on $(X\setminus\{\ell\})\cup Y$ obtained by identifying the root of $T$ with the leaf $\ell$ of $N$.

**Theorem.** For a tree-metrizable network $N$, a tree $T$ and a leaf $\ell$ of $N$, the leaf-graft $N\#_\ell T$ (root of $T$ identified with $\ell$) is tree-metrizable iff $N$ is.

## Expansion

Leaf-grafting a tree onto a leaf adds the same pendant lengths to all distances involving that leaf, so four-point conditions on new quartets reduce to old ones, giving the replacement theorem.

## Sources

- M. Hendriksen, A. Francis, "Tree-metrizable HGT networks", arXiv:1908.08647 (2019), Theorem 4.3 (Replacement Theorem), <https://doi.org/10.48550/arXiv.1908.08647>.
