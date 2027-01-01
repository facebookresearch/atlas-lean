# Sine product modes for Dirichlet boxes

Let $d\ge1$ be an integer. On the box $B=\prod_{j=1}^{d}(0,a_j)$, with $a_j>0$, impose zero values on all faces. The eigenfunctions of $-\Delta$ can be chosen as the products

$$u_m(x)=\prod_{j=1}^{d}\sin(\pi m_j x_j/a_j),\qquad \lambda_m=\pi^2\sum_{j=1}^{d}m_j^2/a_j^2,\qquad m\in\{1,2,\ldots\}^d.$$

The functions are smooth on the closed box, vanish on every face, and satisfy $-\Delta u_m=\lambda_m u_m$. They form an orthogonal basis of $L^2(B)$ without normalization, so the Dirichlet spectrum has one entry for each index.

## Depends on

- [Dirichlet spectrum of an open set](../../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/is-dirichlet-spectrum.md)
- [Euclidean space $\mathbb{R}^n$](../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)

## Proof depends on

- [The sine Hilbert basis of $L^2((0, 1))$](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): rescale the unit-interval sine basis to each side length.
- [Dirichlet eigenvalues of the Laplacian on the unit interval](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-laplacian-eigenvalue.md): rescaling to $(0,a_j)$ gives the eigenvalue $(\pi m_j/a_j)^2$. The coordinate second derivatives add, and each product vanishes on every face.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): expand in each interval sine basis in turn. If a square-integrable function is orthogonal to every product, all its iterated coefficients vanish; one-dimensional completeness in each variable gives that the function is zero almost everywhere. Thus the products exhaust the box modes.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=374), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.2.2, separated Dirichlet modes (13.2.3)–(13.2.4), p. 364, and Theorem 13.2.2(i), p. 365. For the coordinatewise Fourier expansion see §4.B, pp. 170–171; for separation on a rectangle and its higher-dimensional and Neumann extensions see §6.6.1, (6.6.2)–(6.6.11) and Remark 6.6.2(a,b), pp. 235–237.
- The formulas are stated here by Ivrii; their proof by separation of variables is posed as an exercise in §13.2.2, Exercise 13.2.1, p. 364.
