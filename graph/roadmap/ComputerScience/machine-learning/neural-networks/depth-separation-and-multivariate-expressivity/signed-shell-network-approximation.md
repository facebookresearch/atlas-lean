# Width and squared error for networks approximating signed radial shells

Let $d\ge 2$, $n\ge 1$, and $w\ge 1$ be integers. Let $[a_i,b_i]$, $1\le i\le n$, be pairwise disjoint intervals with $0<a_i<b_i$, and choose $s_i\in\{-1,1\}$. Write $B_t(x)=\mathbf{1}\{\|x\|_2\le t\}$ for $t>0$ and $S(x)=\sum_{i=1}^{n}s_i\mathbf{1}\{a_i\le\|x\|_2\le b_i\}$, with $\|\cdot\|_2$ the Euclidean norm and $\mathbf{1}\{P\}$ the indicator of $P$. Let $\mu$ be a probability measure on $\mathbb R^d$ with a continuous Lebesgue density, and let $\varepsilon\ge 0$. For a fixed Borel measurable activation $\sigma:\mathbb R\to\mathbb R$, a two-layer network of width at most $W$ means a sum of at most $W$ terms $c\sigma(u^\top x+\beta)$ with $u\in\mathbb R^d$ and $c,\beta\in\mathbb R$. Suppose that for every $t\in\{a_i,b_i:1\le i\le n\}$ there is such a network $H_t$ of width at most $w$ with $\int_{\mathbb R^d}(H_t-B_t)^2\,d\mu\le\varepsilon$. Then there is a two-layer network $H$ with activation $\sigma$ and width at most $2nw$ such that

$$
\int_{\mathbb R^d}(H-S)^2\,d\mu\le 4n^2\varepsilon.
$$

## Depends on

None.

## Proof depends on

- [Signed radial shell sums as differences of ball indicators](signed-radial-shell-ball-decomposition.md)

## Sources

- I. Safran and O. Shamir, Depth-width tradeoffs in approximating natural functions with neural networks, Proceedings of the 34th International Conference on Machine Learning (ICML 2017), PMLR 70, 2979–2987, https://proceedings.mlr.press/v70/safran17a.html, Section 3, proof of Theorem 1, triangle-inequality estimate and width count following equation (4).
