# GFB tree minimizes subtree-size products

This page asks which rooted binary tree shape with $n$ leaves makes the product of the shifted subtree sizes $n_v+c$ over its internal vertices smallest. It also covers any strictly increasing transform of that product.

**Setting.** Let $\mathcal{BT}^*_n$ be the set of rooted binary tree shapes with $n$ leaves, where $n\ge2$. For an internal vertex $v$ of $T$ let $n_v$ be the number of leaves below $v$, and let $\mathring V(T)$ be the set of internal vertices. The *GFB tree* $T_n^{gfb}$ starts from a forest of $n$ single vertices and repeatedly joins two of the smallest remaining trees until one tree is left. For a real constant $c>-2$ define

$$\pi_c(T)=\prod_{v\in\mathring V(T)}(n_v+c).$$

This product is positive because $n_v\ge2$. A function $g$ is strictly increasing if $g(x)>g(y)$ whenever $x>y$.

**Theorem.** For $c>-2$ and any strictly increasing $g$, $T_n^{gfb}$ is the unique minimizer of $g(\pi_c(T))$ among all $T\in\mathcal{BT}^*_n$.

## Expansion

The product case follows by taking logarithms, since $\log(n_v+c)$ is strictly increasing and strictly concave on $n_v\ge2$ when $c>-2$.

## Depends on

None.

## Proof depends on

- [GFB tree minimizes concave subtree-size sums](gfb-tree-minimizes-concave-subtree-size-sums.md)

## Sources

- S. Cleary, M. Fischer, K. St. John, "The GFB Tree and Tree Imbalance Indices", *Bulletin of Mathematical Biology* 87(10) (2025), 145, Section 4.1, Corollary cor:prodmin, <https://doi.org/10.1007/s11538-025-01522-1> (preprint arXiv:2502.12854).
