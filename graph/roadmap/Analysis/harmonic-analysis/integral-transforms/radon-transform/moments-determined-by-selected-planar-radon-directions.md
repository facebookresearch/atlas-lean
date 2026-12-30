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

- [Two-dimensional Fourier transform](fourier2.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)
- [Smooth partitions of unity subordinate to a finite open cover](../../../distributions/test-function-partition-of-unity.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Plancherel inner-product identity on $L^2$](../../time-frequency-representations/plancherel-inner-product-identity.md)

## Expansion

A good expansion links:

- A page for the invertibility of a square Vandermonde matrix at distinct real nodes.
- A page stating that a directional derivative maps the real homogeneous binary forms of degree $l\ge1$ onto those of degree $l-1$.
- A page stating that a real polynomial on $\mathbb R^2$ vanishing on a nonempty open set is zero.
- A page for integration by parts in a fixed direction against a compactly supported smooth function on $\mathbb R^2$.

## Related topics

- [Fourier slice theorem and injectivity of the Radon transform on Schwartz functions](radon-can-be-diagonalized-and-pseudo-inv.md): the slice theorem gives full-data injectivity on Schwartz functions. Here compact support permits uniqueness from any infinite set of directions, and the finite-direction result identifies exactly which polynomial tests the data determine.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=199), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.2.A, Definition 5.2.A.1 (MFT), printed p. 189, for the negative-exponent multidimensional Fourier convention of the linked two-dimensional Fourier transform, with the frequency rescaled and the fixed normalization omitted here.

The main result is derived here.
