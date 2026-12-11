# Mixed derivative of lower-orthant probabilities

Let $\mu$ be a Borel probability measure on $\mathbb R^d$, $d\ge1$. Set $P(x)=\mu(\prod_{j=1}^d(-\infty,x_j))$, using open lower orthants. Regard the bounded function $P$ as a distribution by integration against Lebesgue measure. Its mixed distributional derivative, once in every coordinate, is $\mu$:

$$\big\langle\partial_1\cdots\partial_d P,\varphi\big\rangle=\int_{\mathbb R^d}\varphi(y)\,d\mu(y)\qquad(\varphi\in C_c^\infty(\mathbb R^d;\mathbb R)).$$

Here the word density refers to a distribution: no absolute continuity of $\mu$ with respect to volume, or classical differentiability of $P$, is assumed.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Test function on an open set](../../../partial-differential-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)

## Proof depends on

- [The full derivative of a distribution](../exists-fderiv-distribution.md): each transfer of a derivative to the test contributes a minus sign. The pairing is $(-1)^d\int P(x)\,\partial_1\cdots\partial_d\varphi(x)\,dx$.
- [Product integral as an iterated integral](../../../../MeasureTheory/integration/iterated-integrals/product-integral-as-an-iterated-integral.md): insert $P(x)=\int\mathbf 1_{\{y_j<x_j\ \forall j\}}\,d\mu(y)$ and exchange integrals. The indicator is Borel and the absolute double integral is bounded by $\mu(\mathbb R^d)\int|\partial_1\cdots\partial_d\varphi|\,dx<\infty$.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integrate successively over $x_j>y_j$. Each upper endpoint term vanishes by compact support, leaving a minus sign and evaluation at $y_j$. The $d$ signs cancel the distributional ones. Endpoints of these Lebesgue integrals do not affect the result, even when $\mu$ has atoms.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=351), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §11.3.2, discussion of lower-orthant charge or probability and equation (11.3.3), pp. 341–342; distributional differentiation in §11.1.3, Definition 11.1.8, (11.1.9), p. 334. Ivrii states the density identity; the product-test-variable integration below is a verification.
