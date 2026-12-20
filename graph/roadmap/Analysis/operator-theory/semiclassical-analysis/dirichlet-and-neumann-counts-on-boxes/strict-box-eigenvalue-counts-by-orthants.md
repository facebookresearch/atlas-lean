# Strict box eigenvalue counts by orthants

Let $d\ge1$ be an integer. For $B=\prod_{j=1}^d(0,a_j)$ with $a_j>0$, let $N_D(\Lambda)$ and $N_N(\Lambda)$ count the Dirichlet and Neumann eigenvalues of $-\Delta$ strictly below the real threshold $\Lambda$, with multiplicity. Put

$$E_\Lambda=\left\{x\in\mathbb R^d:\sum_{j=1}^d x_j^2/a_j^2<\Lambda/\pi^2\right\}.$$

Then $N_D(\Lambda)$ counts integer points of $E_\Lambda$ with every coordinate strictly positive, whereas $N_N(\Lambda)$ counts those with every coordinate nonnegative. Neither count includes a point on the ellipsoidal level surface. The Neumann origin is counted precisely when $\Lambda>0$.

$N_D$ uses the Dirichlet spectrum of the open box. For $N_N$ the eigenvalues, with multiplicity, are those of the self-adjoint operator of the form $v\mapsto\int_B |\nabla v|^2$ on $H^1(B)$. The count in each case is strict at the threshold.

## Depends on

- [Dirichlet spectrum of an open set](../../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/is-dirichlet-spectrum.md)
- [Euclidean space $\mathbb{R}^n$](../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Eigenvalue counting function](../../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/counting-function.md)
- [The standard integer lattice](../../../../Geometry/discrete-geometry/part-01/lattice-points-in-dilated-regions/std-lattice.md)
- [Sobolev space $H^1(U)$](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md)

## Proof depends on

- [Sine product modes for Dirichlet boxes](sine-product-modes-for-dirichlet-boxes.md)
- [Cosine product modes for Neumann boxes](cosine-product-modes-for-neumann-boxes.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=375), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.2.1, strict counting convention (13.2.1)–(13.2.2), pp. 363–364; §13.2.2, Theorem 13.2.2, p. 365, with (13.2.3)–(13.2.6), p. 364.
