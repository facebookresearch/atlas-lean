# Which polynomial moments do selected planar Radon directions determine?

Let $f\in C_c^\infty(\mathbb R^2;\mathbb R)$. For every measured unit normal $u$, suppose the complete projection profile $p\mapsto R_u f(p)$ is known: it is the integral of $f$ over the line $x\cdot u=p$ with respect to arclength. Count $u$ and $-u$ as one direction, since their profiles differ only by reversal of $p$. For a real homogeneous polynomial $P$ of degree $k\ge0$, call the moment $\int_{\mathbb R^2} P(x)f(x)\,dx$ **determined** if every two inputs with identical measured profiles have the same moment.

For $m\ge1$ distinct measured directions with normals $u_1,\ldots,u_m$, the determined tests of degree $k$ are exactly

$$
 \operatorname{span}_{\mathbb R}\{(u_j\cdot x)^k:1\le j\le m\}.
$$

This space has dimension $\min(m,k+1)$. In particular all moments up to degree $m-1$ are determined. For every homogeneous test outside the span and **every** open ball of positive radius, two nonnegative smooth probability densities supported compactly inside that ball can have identical full profiles in those directions but different moments for that test. If the set of distinct measured directions is infinite, it determines the entire compactly supported smooth input, whether or not the angle set is dense.

## Depends on

- [Test function on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md), with $U=\mathbb R^2$
- [Radon transform on the plane](radon.md)

## Proof depends on

- [Product integral as an iterated integral](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md), for Fubini's theorem on the plane.
- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md), for orthogonal coordinates adapted to a measured direction.
- [Vandermonde determinant](../../../../Algebra/zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/graph-products-of-root-distances/vandermonde-determinant.md), for the determinant formula at distinct nodes.
- [A directional derivative along a nonzero vector maps real binary forms of degree $l\ge1$ onto those of degree $l-1$, with kernel spanned by the $l$-th power of the orthogonal linear form](directional-derivatives-of-binary-forms.md), for the kernel and surjectivity of a single directional derivative.
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md), for dimensions of kernels.
- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md), for commuting the directional derivatives.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md), for the vanishing integral of a compactly supported derivative along each line.
- [Moving a line derivative across a bilinear pairing](../../../calculus-in-normed-spaces/integration-by-parts-for-directional-derivatives/moving-a-line-derivative-across-a-bilinear-pairi.md), for integration by parts in a fixed direction.
- Evaluations on a product of infinite coordinate sets determine a multivariate polynomial (Mathlib, `MvPolynomial.funext_set`).
- [Smooth partitions of unity subordinate to a finite open cover](../../../distributions/test-function-partition-of-unity.md), for nonnegative smooth compactly supported functions subordinate to a cover and summing to one on a compact set.
- [Stone–Weierstrass theorem for star subalgebras](../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md), with real scalars, for uniform density of polynomials on a compact set.

## Expansion

- Settle the lemma page on directional derivatives of binary forms, then formalize the statement.

## Related topics

- [Fourier slice theorem and injectivity of the Radon transform on Schwartz functions](radon-can-be-diagonalized-and-pseudo-inv.md): the slice theorem gives full-data injectivity on Schwartz functions. Here compact support permits uniqueness from any infinite set of directions, and the finite-direction result identifies exactly which polynomial tests the data determine.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=199), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.2.A, Definition 5.2.A.1 (MFT), printed p. 189, for the negative-exponent multidimensional Fourier convention of the linked two-dimensional Fourier transform, with the frequency rescaled and the fixed normalization omitted here.

The main result is derived here.
