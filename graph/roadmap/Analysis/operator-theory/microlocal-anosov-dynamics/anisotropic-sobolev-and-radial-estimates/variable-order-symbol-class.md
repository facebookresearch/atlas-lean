# Scalar variable-order symbol class

Let $M$ be a closed smooth manifold of dimension $n$. In a coordinate chart $U\subset M$, write $(x,\xi)$ for the induced cotangent coordinates and set $\langle\xi\rangle=(1+|\xi|^2)^{1/2}$, with the Euclidean norm in these coordinates. For a multi-index $\gamma\in\mathbb Z_{\ge 0}^n$, write $|\gamma|=\sum_{j=1}^n\gamma_j$.

Let $m:T^*M\to\mathbb R$ be smooth and satisfy the order-zero estimates: in every such chart, for each compact $K\subset U$ and all multi-indices $\alpha,\beta\in\mathbb Z_{\ge 0}^n$, there is a constant $C>0$ such that

$$
|\partial_\xi^\alpha\partial_x^\beta m(x,\xi)|\le C\langle\xi\rangle^{- |\alpha|}\qquad (x\in K,\ \xi\in\mathbb R^n).
$$

Fix $0\le\delta<1/2$. The scalar class $S^{m(x,\xi)}_{1-\delta,\delta}(M)$ consists of the smooth complex-valued functions $a$ on $T^*M$ such that, in every such chart, for each compact $K\subset U$ and all multi-indices $\alpha,\beta\in\mathbb Z_{\ge 0}^n$, there is a constant $C'>0$ such that

$$
|\partial_\xi^\alpha\partial_x^\beta a(x,\xi)|\le C'\langle\xi\rangle^{m(x,\xi)-(1-\delta)|\alpha|+\delta|\beta|}\qquad (x\in K,\ \xi\in\mathbb R^n).
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- F. Faure and J. Sjöstrand, Upper bound on the density of Ruelle resonances for Anosov flows, Communications in Mathematical Physics 308 (2011), 325–364, doi:10.1007/s00220-011-1349-z, arXiv:1003.0513v1, §4.1.1, Definition 10, equation (45).
- S. Dyatlov and M. Zworski, Dynamical zeta functions for Anosov flows via microlocal analysis, Annales scientifiques de l’École normale supérieure (4) 49 (2016), 543–577, doi:10.24033/asens.2290, arXiv:1306.4203v4, §C.1, equation (C.1) with order zero.
