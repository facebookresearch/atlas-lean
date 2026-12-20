# Second coordinate derivatives of the diagonal kernel

Let $d\ge2$ and let $D$ be the distribution on $\mathbb R^d\times\mathbb R^d$ given by $D(\Phi)=\int\Phi(x,x)\,dx$. With output coordinate $x$, input coordinate $y$ and real tests, the Schwartz kernel of $u\mapsto\partial_j\partial_k u$ is

$$K_{jk}=\partial_{x_j}\partial_{x_k}D=-\partial_{x_j}\partial_{y_k}D=\partial_{y_j}\partial_{y_k}D.$$

The indices need not be distinct. Moving one differentiation from output to input reverses the sign; moving both preserves it.

## Depends on

- [Schwartz kernel theorem](../schwartz-kernel-theorem.md)
- [The full derivative of a distribution](../../distributional-derivatives/exists-fderiv-distribution.md): the kernels use distributional coordinate derivatives.
- [Convergence of test functions](../../spaces-of-test-functions/convergence-of-test-functions.md): continuity on tests is part of the distribution hypothesis.
- [Test function on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): use real smooth compactly supported tests, on $\mathbb R^d$ for $u,v$ and on $\mathbb R^{2d}$ for $\Phi$.

## Proof depends on

- [Identity and first derivative kernels on the diagonal](identity-and-first-derivative-kernels-on-the-diagonal.md): differentiate $\partial_{x_k}D=-\partial_{y_k}D$. Moving the other differentiation in the same way gives the all-input expression.
- [The full derivative of a distribution](../../distributional-derivatives/exists-fderiv-distribution.md): two input derivatives have two minus signs on a test $v(x)u(y)$, giving the pairing $\int v(x)\partial_j\partial_k u(x)\,dx$.
- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md): successive distributional derivatives commute because their values on smooth tests involve the commuting mixed partials of the tests.
- [Schwartz kernel theorem](../schwartz-kernel-theorem.md): the all-input expression pairs with $v\otimes u$ as $\int v\,\partial_j\partial_k u$; uniqueness on product tests identifies the kernel of this operator.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=351), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §11.3.1, (11.3.2), p. 340, and the multidimensional clause of Example 11.3.1(d), p. 341; distributional derivative convention (11.1.9), p. 334.
