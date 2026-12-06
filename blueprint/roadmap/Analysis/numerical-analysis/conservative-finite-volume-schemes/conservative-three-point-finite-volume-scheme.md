# Conservative three-point finite-volume scheme and discrete mass conservation

A finite-volume discretization of a 1D scalar conservation law $u_t + f(u)_x = 0$ updates cell averages via a consistent numerical flux across cell interfaces, ensuring exact discrete conservation of total mass.

Let $f \in C(\mathbb{R})$ be a flux function, let $\Delta x > 0$ and $\Delta t > 0$ with mesh ratio $\lambda = \Delta t / \Delta x$, and let $U_j^n \in \mathbb{R}$ ($j \in \mathbb{Z}$) represent the cell average on $[(j - \frac{1}{2})\Delta x, (j + \frac{1}{2})\Delta x]$ at time $t_n = n \Delta t$. A three-point explicit scheme is in conservation form if there exists a continuous numerical flux $F : \mathbb{R}^2 \to \mathbb{R}$ such that

$$
U_j^{n+1} = U_j^n - \lambda \bigl( F(U_j^n, U_{j+1}^n) - F(U_{j-1}^n, U_j^n) \bigr) \qquad (j \in \mathbb{Z}).
$$

The scheme is consistent with $f$ if $F(u, u) = f(u)$ for every $u \in \mathbb{R}$ (and is locally Lipschitz consistent when $F$ is locally Lipschitz on $\mathbb{R}^2$). Whenever $F$ is locally Lipschitz and $U^n \in \ell^1(\mathbb{Z})$ with $f(0) = 0$ (or on any finite periodic grid), the interface fluxes telescope identically, yielding exact discrete conservation:

$$
\sum_j U_j^{n+1} \Delta x = \sum_j U_j^n \Delta x.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- [R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge Univ. Press, 2002](https://doi.org/10.1017/CBO9780511791253), Section 4.1, pp. 64–67, and Section 12.9, pp. 237–239.
