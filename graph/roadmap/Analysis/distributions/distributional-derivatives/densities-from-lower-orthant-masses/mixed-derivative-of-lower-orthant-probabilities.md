# Mixed derivative of lower-orthant probabilities

Let $\mu$ be a Borel probability measure on $\mathbb R^d$, $d\ge1$. Set $P(x)=\mu(\prod_{j=1}^d(-\infty,x_j))$, using open lower orthants. Regard the bounded function $P$ as a distribution by integration against Lebesgue measure. Its mixed distributional derivative, once in every coordinate, is $\mu$:

$$\big\langle\partial_1\cdots\partial_d P,\varphi\big\rangle=\int_{\mathbb R^d}\varphi(y)\,d\mu(y)\qquad(\varphi\in C_c^\infty(\mathbb R^d;\mathbb R)).$$

Here the word density refers to a distribution: no absolute continuity of $\mu$ with respect to volume, or classical differentiability of $P$, is assumed.

## Depends on

- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [The full derivative of a distribution](../exists-fderiv-distribution.md)
- [Convergence of test functions](../../spaces-of-test-functions/convergence-of-test-functions.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Test function on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)

## Proof depends on

- [The full derivative of a distribution](../exists-fderiv-distribution.md): transferring each coordinate derivative to the test function contributes a minus sign.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): interchanges integration over thresholds with integration against the probability law in the independent verification.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): compact support permits evaluating the integral over each upper ray at its finite lower endpoint.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=351), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §11.3.2, discussion of lower-orthant charge or probability and equation (11.3.3), pp. 341–342; distributional differentiation in §11.1.3, Definition 11.1.8, (11.1.9), p. 334. Ivrii states the density identity without giving the Fubini proof in this passage.
