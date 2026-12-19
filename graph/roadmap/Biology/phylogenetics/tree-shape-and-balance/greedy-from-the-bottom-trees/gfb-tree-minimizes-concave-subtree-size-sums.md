# GFB tree minimizes concave subtree-size sums

This page asks which rooted binary tree shape with $n$ leaves makes the sum of $f(n_v)$ over its internal vertices as small as possible when $f$ is strictly increasing and strictly concave. Here $n_v$ is the number of leaves below $v$.

**Setting.** Let $\mathcal{BT}^*_n$ be the set of rooted binary tree shapes with $n$ leaves. For an internal vertex $v$ of $T$ let $n_v$ be the number of leaves below $v$, and let $\mathring V(T)$ be the set of internal vertices. The *GFB tree* $T_n^{gfb}$ starts from a forest of $n$ single vertices and repeatedly joins two of the smallest remaining trees until one tree is left. A function $f:\mathbb R_{\ge2}\to\mathbb R$ is strictly increasing if $f(x)>f(y)$ whenever $x>y$. It is strictly concave if $f(\lambda x+(1-\lambda)y)>\lambda f(x)+(1-\lambda)f(y)$ for all $\lambda\in(0,1)$ and all $x\ne y$. For such $f$ define

$$\Phi_f(T)=\sum_{v\in\mathring V(T)} f(n_v).$$

**Theorem.** For $n\ge2$ and $f$ strictly increasing and strictly concave, $T_n^{gfb}$ is the unique tree in $\mathcal{BT}^*_n$ minimizing $\Phi_f$.

## Expansion

Minimality is proved by a smallest-counterexample argument. GFB trees are closed under taking maximal pending subtrees. So if a minimizer $T$ were not GFB, replaying the greedy clustering inside $T$ produces two pending subtrees $T_a,T_b$ that are siblings in $T_n^{gfb}$ but not in $T$. There are two possible configurations. In each one, regrafting so that $T_a$ and $T_b$ become siblings changes the sizes of a chain of ancestors. Strict concavity makes the sum of $f$ over the new sizes strictly smaller, which contradicts minimality.

## Depends on

- [Clade size metaconcept and its extremal trees](../tree-balance-metaconcepts/clade-size-metaconcept.md)

## Proof depends on

None.

## Sources

- S. Cleary, M. Fischer, K. St. John, "The GFB Tree and Tree Imbalance Indices", *Bulletin of Mathematical Biology* 87(10) (2025), 145, Section 4.1, Theorem thm:minphif, <https://doi.org/10.1007/s11538-025-01522-1> (preprint arXiv:2502.12854).
