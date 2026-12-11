# Product indices rank as concave subtree sums

This page relates two families of tree shape statistics built from subtree sizes: transforms of the products $\pi_c$, and sums $\Phi_f$ of a function of the subtree sizes. It asks whether the rankings of trees from the first family already occur in the second.

**Setting.** Let $\mathcal{BT}^*_n$ be the set of rooted binary tree shapes with $n$ leaves, where $n\ge2$. For an internal vertex $v$ of $T$ let $n_v$ be the number of leaves below $v$, and let $\mathring V(T)$ be the set of internal vertices. For $f:\mathbb R_{\ge2}\to\mathbb R$ and a real constant $c>-2$ define

$$\Phi_f(T)=\sum_{v\in\mathring V(T)} f(n_v),\qquad \pi_c(T)=\prod_{v\in\mathring V(T)}(n_v+c).$$

A function is strictly increasing if it maps larger arguments to strictly larger values. It is strictly concave if $f(\lambda x+(1-\lambda)y)>\lambda f(x)+(1-\lambda)f(y)$ for all $\lambda\in(0,1)$ and all $x\ne y$.

**Proposition.** Let $n\ge2$, $c>-2$ and $g$ strictly increasing. Then each $g(\pi_c)$ induces the same ranking as some $\Phi_{f_c}$ with $f_c$ strictly increasing and strictly concave. That is, $g(\pi_c(T))<g(\pi_c(T'))$ if and only if $\Phi_{f_c}(T)<\Phi_{f_c}(T')$, for all $T,T'\in\mathcal{BT}^*_n$.

## Expansion

Take $f_c(i)=\log(i+c)$. Then $\Phi_{f_c}(T)=\log\pi_c(T)$, and $\log(n_v+c)$ is strictly increasing and strictly concave on $n_v\ge2$ when $c>-2$.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Cleary, M. Fischer, K. St. John, "The GFB Tree and Tree Imbalance Indices", *Bulletin of Mathematical Biology* 87(10) (2025), 145, Section 4.2, Proposition prop:subfam, <https://doi.org/10.1007/s11538-025-01522-1> (preprint arXiv:2502.12854).
