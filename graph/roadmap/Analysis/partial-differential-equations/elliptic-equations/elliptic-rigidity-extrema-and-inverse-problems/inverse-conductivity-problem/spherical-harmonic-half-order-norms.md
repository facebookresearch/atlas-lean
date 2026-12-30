# Half-order Sobolev norms in a spherical harmonic basis

Let $d\ge 2$ be an integer and $S=\partial B(0,1)\subset\mathbb R^d$ the round sphere with surface measure. Choose an orthonormal basis $(Y_j)_{j\ge 1}$ of $L^2(S)$ consisting of spherical harmonics. Order it by the eigenvalues of the nonnegative spherical Laplacian, counting multiplicities:

$$
-\Delta_S Y_j=\lambda_j Y_j,\qquad 0=\lambda_1\le\lambda_2\le\cdots.
$$

For $s\in\{-1/2,1/2\}$ use the spectral Sobolev norm. Thus $H^s(S)$ is the completion of the finite sums $u=\sum_j u_jY_j$ in the norm

$$
\|u\|_{H^s(S)}^2=\sum_{j\ge 1}(1+\lambda_j)^s |u_j|^2.
$$

Write $u_j$ also for the coefficient extended by continuity to this completion. There are constants $0<c\le C$ depending only on $d$ and $s$ such that for all $u\in H^s(S)$,

$$
c\|u\|_{H^s(S)}^2
\le \sum_{j\ge 1} j^{2s/(d-1)} |u_j|^2
\le C\|u\|_{H^s(S)}^2.
$$

## Depends on

- [Laplace–Beltrami operator](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)
- [Spherical harmonics on the round sphere](../../../../harmonic-analysis/spherical-harmonics/README.md)

## Proof depends on

- [Spherical harmonics on the round sphere](../../../../harmonic-analysis/spherical-harmonics/README.md)

## Sources

- H. Koch, A. Rüland and M. Salo, [*On instability mechanisms for inverse problems*](https://arxiv.org/pdf/2012.01855v3#page=14), Ars Inveniendi Analytica (2021), Paper No. 7, §2.4, pp. 14–15: the Bessel potential norm, Proposition 2.7 and Definition 2.8, specialized to the round sphere of dimension $d-1$ and orders $\pm 1/2$.
