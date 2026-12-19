# s-hat and Q statistics are imbalance indices

This page is about two tree shape statistics built from subtree sizes: the $\widehat s$-shape statistic of Blum and François and Fill's $Q$-shape statistic. It asks which trees are their extremes and whether they are imbalance indices.

**Setting.** Let $\mathcal{BT}^*_n$ be the set of rooted binary tree shapes with $n$ leaves. For an internal vertex $v$ of $T$ let $n_v$ be the number of leaves below $v$, and let $\mathring V(T)$ be the set of internal vertices. The *GFB tree* $T_n^{gfb}$ starts from a forest of $n$ single vertices and repeatedly joins two of the smallest remaining trees until one tree is left. The *caterpillar* $T_n^{cat}$ has exactly one cherry, that is, exactly one pair of leaves with a common parent. For $n=2^h$ the *fully balanced tree* $T_h^{fb}$ is the tree whose leaves all have depth $h$. With $\log$ the base-2 logarithm, define

$$\widehat s(T)=\sum_{v\in\mathring V(T)}\log(n_v-1),\qquad Q(T)=\sum_{v\in\mathring V(T)}\log(n_v).$$

These are $\log\pi_c(T)$ for $c=-1$ and $c=0$, where $\pi_c(T)=\prod_{v\in\mathring V(T)}(n_v+c)$. A function $t$ on tree shapes is an *imbalance index* if two conditions hold. For all $n\ge1$, $T_n^{cat}$ is the unique tree maximizing $t$ on $\mathcal{BT}^*_n$. For all $n=2^h$, $T_h^{fb}$ is the unique tree minimizing $t$ on $\mathcal{BT}^*_n$.

**Theorem.** For $n\ge2$, the $\widehat s$-shape statistic $\sum_v\log(n_v-1)$ ($c=-1$, $g=\log$) and Fill's $Q$-shape statistic ($c=0$) are uniquely minimized by the GFB tree and maximized by the caterpillar, so both are imbalance indices.

## Depends on

None.

## Proof depends on

- [GFB tree minimizes subtree-size products](gfb-tree-minimizes-subtree-size-products.md)
- [Caterpillar maximizes subtree-size sums](caterpillar-maximizes-subtree-size-sums.md)

## Sources

- S. Cleary, M. Fischer, K. St. John, "The GFB Tree and Tree Imbalance Indices", *Bulletin of Mathematical Biology* 87(10) (2025), 145, Section 4.2, Corollary cor:sshape, <https://doi.org/10.1007/s11538-025-01522-1> (preprint arXiv:2502.12854).
