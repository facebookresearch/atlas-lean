# Forward coordinate action on a scalar distribution

Write $\mathcal D(U)=C_c^\infty(U;\mathbb C)$ for the smooth compactly supported tests on an open set $U\subset\mathbb R^d$ with $d\ge1$. A scalar distribution acts complex-linearly and continuously on these tests. Let $U,V$ be open in $\mathbb R^d$, let $u$ be a distribution with support contained in $U$, and let $\Phi:U\to V$ be a smooth bijection with nowhere zero Jacobian determinant. In the scalar-function convention, its forward coordinate action $\Phi_*u$ on a test $\varphi\in\mathcal D(V)$ is defined by

$$\langle\Phi_*u,\varphi\rangle=\left\langle u,\;x\mapsto |\det D\Phi(x)|\,\varphi(\Phi(x))\right\rangle.$$

The Jacobian is evaluated in the source coordinates and multiplies the test before $u$ acts. The pullback of the test by itself is $\varphi\circ\Phi$.

## Depends on

- [Variable-order neighbourhoods in the space of test functions](../../spaces-of-test-functions/variable-order-test-function-neighbourhoods.md)
- [Jacobian matrix](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Determinant of a linear map](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Inverse function theorem](../../../calculus-in-normed-spaces/inverse-function-theorem.md): a smooth bijection with nowhere vanishing Jacobian has a smooth inverse, so compact sets in the target pull back to compact sets in the source.
- [Convergence of test functions](../../spaces-of-test-functions/convergence-of-test-functions.md): the inverse function theorem gives a smooth inverse, so tests supported in a fixed compact $K\subset V$ pull back to the compact $\Phi^{-1}(K)\subset U$. On this compact set the derivatives of the Jacobian weight and the coordinate map through any fixed order are bounded. The product and chain rules give continuity in the corresponding fixed-support seminorms.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=346), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §11.2.2, Definition 11.2.4, (11.2.3), and Remark 11.2.3(a)–(b), p. 336. Test functions on open sets are specified in Remark 11.2.2 on the same page.
