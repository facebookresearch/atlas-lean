# The first Dirichlet level of multiplicity three on the square

For the Dirichlet Laplacian $-\Delta$ on $(0,\pi)^2$, the first eigenvalue of multiplicity greater than two is $50$. Its eigenspace has dimension three. With $u_{pq}(x,y)=\sin(px)\sin(qy)$, a basis is $u_{17},u_{71},u_{55}$, where the subscripts here denote the ordered pairs $(1,7),(7,1),(5,5)$.

Interchanging coordinates accounts for the first two modes. The third is not another ordering of that pair: $1^2+7^2=5^2+5^2$.

## Depends on

- [Dirichlet spectrum of an open set](../../p-lya-s-conjecture-on-laplacian-eigenvalues/is-dirichlet-spectrum.md): use zero boundary values on all four sides and count the dimension of each eigenspace.
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md): in these Cartesian coordinates the positive operator is minus the sum of the two pure second derivatives.

## Proof depends on

- [Second derivative of a Dirichlet sine eigenfunction](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-iterated-deriv-two.md): rescale the interval to $(0,\pi)$. The product of modes with positive integer indices $p,q$ vanishes on the boundary and has eigenvalue $p^2+q^2$.
- [The sine Hilbert basis of $L^2([0, 1])$](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): the rescaled one-dimensional sine system is complete and orthogonal; applying it successively in the two variables gives a complete orthogonal family of products. Thus eigenvalue multiplicity counts ordered positive index pairs, not unordered decompositions.
- [Product integral as an iterated integral](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md): for completeness of the products, take a square-integrable function orthogonal to all of them. For each fixed first index its partial sine coefficient is square integrable and has all second-variable coefficients zero. Intersect the countably many full-measure sets and use one-dimensional completeness once more. For levels at most $50$ it then suffices to list the sums of the positive squares $1,4,9,16,25,36,49$. No smaller level uses two distinct unordered pairs.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=383), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.3.2, Example 13.3.1, the separated formula (13.3.1) and part (j), printed p. 373. The exact multiplicity count uses the positive-index Dirichlet box count of Theorem 13.2.2(i), p. 365.
