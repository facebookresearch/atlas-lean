# Translation and linear substitution of a scalar distribution

Write $\mathcal D(U)=C_c^\infty(U;\mathbb C)$ for the smooth compactly supported tests on an open set $U\subset\mathbb R^d$ with $d\ge1$. A scalar distribution acts complex-linearly and continuously on these tests. Let $u$ be a distribution on $\mathbb R^d$, let $a\in\mathbb R^d$ and let $A$ be an invertible real $d\times d$ matrix. The translate denoted by $u(\cdot-a)$ and the linear substitution denoted by $u(A\,\cdot)$ are defined, respectively, by

$$\langle u(\cdot-a),\varphi\rangle=\langle u,x\mapsto\varphi(x+a)\rangle,\qquad \langle u(A\,\cdot),\varphi\rangle=|\det A|^{-1}\langle u,x\mapsto\varphi(A^{-1}x)\rangle.$$

Both identities specify actions on $\varphi\in\mathcal D(\mathbb R^d)$, not pointwise evaluations of $u$.

## Depends on

- [Variable-order neighbourhoods in the space of test functions](../../spaces-of-test-functions/variable-order-test-function-neighbourhoods.md)
- [The homeomorphism of an invertible affine map](../affine-homeomorph.md)
- [Determinant of a linear map](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md)

## Proof depends on

- [Continuous affine pullback on the test-function space](../affine-precomp-clm-2.md): the translation acts on the test by the affine map with identity linear part and offset a. It is continuous on the test space; complex linearity follows from pointwise composition.
- [A scalar-normalized affine pullback](../affine-scale-clm.md): for the substitution use the inverse linear map and the real weight given by the reciprocal absolute determinant. This acts continuously on the tests, so it may be composed with the distribution.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=343), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §11.1.2, Definition 11.1.3, p. 331, and §11.1.3, Definitions 11.1.6–11.1.7, (11.1.7)–(11.1.8), p. 333.
