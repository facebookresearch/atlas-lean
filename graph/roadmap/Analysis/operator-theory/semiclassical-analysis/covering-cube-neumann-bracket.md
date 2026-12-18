# Covering-cube Neumann upper bracket

Let $\Omega\subset\mathbb R^d$ be a nonempty bounded open set, with integer $d\ge2$. Let $Q_1,\ldots,Q_m$ be a finite family of closed axis-parallel cubes of positive side length, with pairwise disjoint interiors $Q_j^\circ$, such that $\Omega\subseteq\bigcup_{j=1}^m Q_j$. Let $N_D(\Omega;\lambda)$ count the eigenvalues of the variational Dirichlet Laplacian $-\Delta$ on $\Omega$ strictly below $\lambda$, with multiplicity. On each cube interior $B=Q_j^\circ$, let $N_N(B;\lambda)$ be the strict count with multiplicity for the Neumann Laplacian defined by the energy $\int_B|\nabla u|^2\,dx$ on the space of square-integrable functions with square-integrable weak gradient. For every $\lambda\in\mathbb R$,

$$
N_D(\Omega;\lambda)\le\sum_{j=1}^m N_N(Q_j^\circ;\lambda).
$$

## Depends on

- [Eigenvalue counting function](../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/counting-function.md)
- [Dirichlet spectrum of an open set](../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/is-dirichlet-spectrum.md)

## Proof depends on

- [Sobolev space $H^1_0(U)$](../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h10-on.md)
- [Variational Eigenvalue antitone](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/variational-laplace-eigenvalues-on-riemannian-ma/variational-eigenvalue-antitone.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf), University of Toronto online textbook, snapshot of 7 June 2021 (PDF © 2026), §13.2.3, pp. 367–368, Neumann trial-space enlargement preceding (13.2.10).
