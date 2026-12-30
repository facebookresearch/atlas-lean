# Constant Stokes and connection matrices of the linear system in canonical frames

Let $W$, $\Gamma$, $U$, $V$, $E_i$ and $V_i$ be as on the page on the [compatibility of the linear system](canonical-frame-system-and-darboux-egoroff-equations.md), with $W$ connected, and suppose that the system

$$
\frac{\partial Y}{\partial z} = \Bigl( U + \frac{V}{z} \Bigr) Y , \qquad \partial_i Y = (z E_i + V_i) Y \qquad (i = 1, \dots, N)
$$

is compatible. A *canonical solution* in a sector $\Sigma = \{ z : |z| > r, \ \alpha < \arg z < \beta \}$ with $\beta - \alpha > \pi$ is a holomorphic map $Y : \Sigma \times W \to \mathrm{GL}_N(\mathbb C)$ that satisfies the first equation and has the asymptotic behavior

$$
Y(z, u) \, e^{- z U} = 1 + \frac{F_1(u)}{z} + O \Bigl( \frac{1}{z^2} \Bigr) \qquad (z \to \infty \text{ in } \Sigma)
$$

uniformly for $u$ in compact subsets of $W$, with a holomorphic matrix function $F_1$. Here $z$ is a point of the universal cover of $\mathbb C^*$.

1. A canonical solution satisfies all equations $\partial_i Y = (z E_i + V_i) Y$.
2. Let $Y$ and $Y'$ be canonical solutions in sectors $\Sigma$ and $\Sigma'$ with nonempty intersection. Then $Y^{-1} Y'$, the Stokes matrix of the pair, is a constant matrix: it depends neither on $z$ nor on $u$.
3. Let $Y$ be a canonical solution, continued to all $z$ in the universal cover of $\mathbb C^*$. The matrix $M$ with $Y(e^{2 \pi i} z, u) = Y(z, u) M$ is constant. If $Y_0$ is an invertible solution of the whole system, for example one that is normalized at $z = 0$, then the connection matrix $Y_0^{-1} Y$ is constant.

The existence of canonical solutions is not part of the statement.

## Depends on

- [Compatibility of the linear system in canonical frames and the Darboux–Egoroff equations](canonical-frame-system-and-darboux-egoroff-equations.md)

## Proof depends on

- [Compatibility of the linear system in canonical frames and the Darboux–Egoroff equations](canonical-frame-system-and-darboux-egoroff-equations.md)
- [Cauchy's estimate for derivatives](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/cauchy-estimate-for-derivatives.md), for the derivatives of the asymptotic expansion
- [Identity theorem for analytic functions](../../../../../Analysis/complex-analysis/cauchy-theory/identity-theorem-for-analytic-functions.md)
- [Global analytic solutions of linear systems on a simply connected domain](../../../../../Analysis/complex-analysis/differential-equations-in-the-complex-domain/global-solutions-of-analytic-linear-systems.md), for the continuation in $z$

## Expansion

A good expansion shows that $Y^{-1} (\partial_i Y - (z E_i + V_i) Y)$ does not depend on $z$, and that its entries vanish because every sector of opening greater than $\pi$ contains directions in which a given exponential function $e^{z (u_a - u_b)}$ grows.

## Sources

- B. Dubrovin, *Painlevé transcendents in two-dimensional topological field theory*, in *The Painlevé Property*, Springer, 1999, <https://doi.org/10.1007/978-1-4612-1532-5_6>, §4 (not read; unverified), for the Stokes matrices and the isomonodromy.

The form given here and its proof are derived here.
