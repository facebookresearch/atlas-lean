# Distributional density on a coordinate hyperplane

Fix $a\in\mathbb R$ and $d\ge2$. Suppose a probability measure $\mu$ on $\mathbb R^d$ is concentrated on $x_1=a$, and its remaining coordinates $y=(x_2,\ldots,x_d)$ have Lebesgue density $h\ge0$ with $\int h\,dy=1$. Its distributional density in the ambient space is $\delta_a\otimes h$: for every real test function,

$$\int_{\mathbb R^d}\varphi\,d\mu=\langle\delta_a\otimes h,\varphi\rangle=\int_{\mathbb R^{d-1}}h(y)\varphi(a,y)\,dy.$$

The Dirac factor acts only in the first coordinate. The right side integrates over the hyperplane, not against a function density for $d$-dimensional Lebesgue measure.

## Depends on

- [Tensor product of distributions](../../oscillatory-integrals-and-kernels/tensor-product-of-distributions.md)
- [Convergence of test functions](../../spaces-of-test-functions/convergence-of-test-functions.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Test function on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Change of variables formula for expected values](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md): let $Y$ be the projection to the last $d-1$ coordinates and $i_a(y)=(a,y)$. Since $i_a(Y(x))=x$ almost surely under the given law, that law is the image of its tangential marginal $h(y)\,dy$ under $i_a$. Apply the image-measure integration rule to the test function.
- [Tensor product of distributions](../../oscillatory-integrals-and-kernels/tensor-product-of-distributions.md): the tensor-product test action integrates in $y$ and evaluates the other variable at $a$. This agrees with the image law on every test, not just on tests which factor.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=352), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §11.3.2, Example 11.3.2(b), p. 342, with (11.3.3), pp. 341–342, and the direct product in Definition 11.1.10, (11.1.11), p. 335. For the regular distribution of $h$ and the translated point evaluation see Remark 11.1.2(c), (11.1.5), p. 332, and Exercise 11.1.2(b), p. 333. The displayed test action spells out the product in separate variables.
- Pinned Mathlib: [action of the Dirac distribution on a real test function](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/Distribution.lean#L198-L210), used here only for evaluation at $a$ in the first coordinate.
