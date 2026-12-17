# Affine transfer of an ellipsoid approximation to a ball

Let $d\ge 2$ and $w\ge 1$ be integers, let $A\in\mathbb R^{d\times d}$ be invertible, and take $b\in\mathbb R^d$ and $r,t>0$. Put $T(x)=(t/r)(Ax+b)$. For a continuous probability density $\rho$ with respect to Lebesgue measure on $\mathbb R^d$, set $\gamma(x)=|\det((t/r)A)|\rho(T(x))$. Fix a Borel measurable activation $\sigma:\mathbb R\to\mathbb R$. A two-layer network of width at most $w$ here is a function $F(x)=\sum_{j=1}^{m}a_j\sigma(u_j^\top x+\beta_j)$ with $1\le m\le w$, $u_j\in\mathbb R^d$, and $a_j,\beta_j\in\mathbb R$. For every such network $F$, the function $H=F\circ T^{-1}$ is also a two-layer network with the same activation and width at most $w$, and

$$
\int_{\mathbb R^d}\bigl(H(y)-\mathbf{1}\{\|y\|_2\le t\}\bigr)^2\rho(y)\,dy
=\int_{\mathbb R^d}\bigl(F(x)-\mathbf{1}\{\|Ax+b\|_2\le r\}\bigr)^2\gamma(x)\,dx.
$$

Here $\|\cdot\|_2$ is the Euclidean norm and $\mathbf{1}\{P\}$ equals $1$ when $P$ holds and $0$ otherwise.

## Depends on

None.

## Proof depends on

None.

## Sources

- I. Safran and O. Shamir, Depth-width tradeoffs in approximating natural functions with neural networks, Proceedings of the 34th International Conference on Machine Learning (ICML 2017), PMLR 70, 2979–2987, https://proceedings.mlr.press/v70/safran17a.html, Section 3, proof of Theorem 1, equations (1)–(4).
