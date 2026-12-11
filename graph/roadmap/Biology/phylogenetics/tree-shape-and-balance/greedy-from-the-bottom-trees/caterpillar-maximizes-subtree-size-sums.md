# Caterpillar maximizes subtree-size sums

This page asks which rooted binary tree shape with $n$ leaves makes the sum of $f(n_v)$ over its internal vertices as large as possible when $f$ is only assumed strictly increasing. Here $n_v$ is the number of leaves below $v$.

**Setting.** Let $\mathcal{BT}^*_n$ be the set of rooted binary tree shapes with $n$ leaves. For an internal vertex $v$ of $T$ let $n_v$ be the number of leaves below $v$, and let $\mathring V(T)$ be the set of internal vertices. The *caterpillar* $T_n^{cat}$ has exactly one cherry, that is, exactly one pair of leaves with a common parent. A function $f:\mathbb R_{\ge2}\to\mathbb R$ is strictly increasing if $f(x)>f(y)$ whenever $x>y$. For such $f$ define

$$\Phi_f(T)=\sum_{v\in\mathring V(T)} f(n_v).$$

**Theorem.** For $n\ge2$ and $f$ strictly increasing, $T_n^{cat}$ is the unique tree maximizing $\Phi_f$ on $\mathcal{BT}^*_n$.

## Expansion

The maximum uses only monotonicity: the caterpillar realizes the largest possible multiset of subtree sizes $\{2,3,\dots,n\}$.

## Depends on

- [Clade size metaconcept and its extremal trees](../tree-balance-metaconcepts/clade-size-metaconcept.md)

## Proof depends on

None.

## Sources

- S. Cleary, M. Fischer, K. St. John, "The GFB Tree and Tree Imbalance Indices", *Bulletin of Mathematical Biology* 87(10) (2025), 145, Section 4.2, Theorem thm:maxphif, <https://doi.org/10.1007/s11538-025-01522-1> (preprint arXiv:2502.12854).
