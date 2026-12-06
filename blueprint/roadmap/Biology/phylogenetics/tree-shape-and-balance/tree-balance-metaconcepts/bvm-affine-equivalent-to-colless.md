# Affine balance value metaconcepts and the Colless index

Let $f(b)=mb+a$ with $m,a\in\mathbb{R}$, let $\Phi^{\mathcal{B}}_f$ be the [balance value metaconcept](balance-value-metaconcept.md), and for a tree shape $T\in\mathcal{BT}^\ast_n$ let $C(T)$ be the [Colless index](../tree-balance-indices/colless-index.md) of $T$ with its leaves given any $n$ distinct labels. This value does not depend on the labeling, because each summand uses only descendant-leaf counts, and [relabeling preserves the Colless index](../tree-balance-indices/colless-index-relabel-2.md). For every $T\in\mathcal{BT}^\ast_n$,

$$\Phi^{\mathcal{B}}_f(T)=m\,C(T)+(n-1)\,a .$$

Hence, if $m>0$, then for all $T_1,T_2\in\mathcal{BT}^\ast_n$ one has $\Phi^{\mathcal{B}}_f(T_1)<\Phi^{\mathcal{B}}_f(T_2)$ if and only if $C(T_1)<C(T_2)$, and the trees minimizing $\Phi^{\mathcal{B}}_f$ on $\mathcal{BT}^\ast_n$ are exactly those minimizing $C$.

## Depends on

- [Balance value metaconcept](balance-value-metaconcept.md)
- [Colless index](../tree-balance-indices/colless-index.md)
- [Relabeling preserves the Colless index](../tree-balance-indices/colless-index-relabel-2.md)

## Proof depends on

None.

## Expansion

A binary tree with $n$ leaves has $n-1$ inner vertices, so summing $mb_T(v)+a$ gives the identity. The trees minimizing the Colless index are characterized on [Characterization of minimal Colless trees](../tree-balance-indices/characterization-of-minimal-colless-trees.md); for $m>0$ the minimum value of $\Phi^{\mathcal{B}}_f$ is therefore $mc_n+(n-1)a$ with $c_n$ the [Minimum Colless index](../tree-balance-indices/minimum-colless-index.md) (the source's Proposition 3.13, part 2).

## Sources

- Mareike Fischer, Tom Niklas Hamann, Kristina Wicke, "Metaconcepts of rooted tree balance", *Bulletin of Mathematical Biology* 87(9) (2025), 134, <https://doi.org/10.1007/s11538-025-01509-y> (preprint arXiv:2506.08614), Remark 3.5 (p. 24) and Corollary 3.7 (p. 25).
