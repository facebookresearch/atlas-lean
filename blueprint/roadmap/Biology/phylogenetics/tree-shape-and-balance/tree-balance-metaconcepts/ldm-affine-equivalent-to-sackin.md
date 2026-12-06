# Affine leaf depth metaconcepts and the Sackin index

Let $f(\delta)=m\delta+a$ with $m,a\in\mathbb{R}$, let $\Phi^{\Delta}_f$ be the [leaf depth metaconcept](leaf-depth-metaconcept.md), and let $S(T)=\sum_x\delta_T(x)$ be the Sackin index. For every $T\in\mathcal{T}^\ast_n$,

$$\Phi^{\Delta}_f(T)=m\,S(T)+n\,a .$$

Hence, if $m>0$, then for all $T_1,T_2\in\mathcal{T}^\ast_n$ one has $\Phi^{\Delta}_f(T_1)<\Phi^{\Delta}_f(T_2)$ if and only if $S(T_1)<S(T_2)$. In particular, for $m>0$ and every $n\ge1$, the minimizers of $\Phi^{\Delta}_f$ on $\mathcal{BT}^\ast_n$ are exactly the minimizers of $S$ there, and both the [greedy-from-the-bottom tree](leaf-depth-metaconcept.md) $T^{gfb}_n$ and the maximally balanced tree $T^{mb}_n$ minimize $\Phi^{\Delta}_f$ on $\mathcal{BT}^\ast_n$.

## Depends on

- [Leaf depth metaconcept](leaf-depth-metaconcept.md)

## Proof depends on

- [Binary minimizers of convex leaf depth metaconcepts are the Sackin minimizers](ldm-sackin-minimizers-convex.md), since $f$ is strictly increasing and convex when $m>0$.

## Expansion

Every tree has exactly $n$ leaves, so the constant term does not depend on $T$; this is where the leaf depth metaconcept differs from the clade size metaconcept on arbitrary trees. For $m>0$, $f$ is strictly increasing and convex, so the [caterpillar is the unique maximizer on arbitrary trees](ldm-caterpillar-maximizes-convex.md) and the [binary minimizers are the Sackin minimizers](ldm-sackin-minimizers-convex.md) (the source's Proposition 3.31).

## Sources

- Mareike Fischer, Tom Niklas Hamann, Kristina Wicke, "Metaconcepts of rooted tree balance", *Bulletin of Mathematical Biology* 87(9) (2025), 134, <https://doi.org/10.1007/s11538-025-01509-y> (preprint arXiv:2506.08614), Remark 3.29 (p. 39) and Proposition 3.31 (pp. 41–42).
