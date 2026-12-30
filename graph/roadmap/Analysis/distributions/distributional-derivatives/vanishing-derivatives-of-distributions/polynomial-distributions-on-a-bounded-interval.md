# Polynomial distributions on a bounded interval

Let $I=(a,b)$ with $a,b\in\mathbb R$ and $a<b$. Let $T$ be a distribution on $I$, a continuous complex-linear functional on the smooth compactly supported complex test functions there. Fix an integer $m\ge 1$. The $m$th distributional derivative of $T$ vanishes if and only if $T$ is represented on $I$ by a polynomial of degree at most $m-1$.

Explicitly, $T^{(m)}=0$ means $T(\varphi^{(m)})=0$ for every $\varphi\in C_c^\infty(I;\mathbb C)$. The polynomial condition means there exist $c_0,\ldots,c_{m-1}\in\mathbb C$ such that for every such test,

$$
T(\varphi)=\int_I\left(\sum_{j=0}^{m-1}c_j x^j\right)\varphi(x)\,dx.
$$

## Depends on

- [Distribution Derivative](../../../../AlgebraicGeometry/constructible-sheaves-and-d-modules/subanalytic-sheaves-and-tempered-distributions/tempered-distribution-section-models/distribution-derivative.md)
- [Complex Distribution](../../../../AlgebraicGeometry/constructible-sheaves-and-d-modules/subanalytic-sheaves-and-tempered-distributions/tempered-distribution-section-models/complex-distribution.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Multi-index monomial](../../../harmonic-analysis/integral-transforms/hausdorff-moment-problem/monomial-2.md): the one-variable power $x^j$.

## Proof depends on

- [Constant distributions on an interval](constant-distributions-on-an-interval.md): the case $m=1$ and the constant of integration in the induction step.
- [Derivative of an integer power](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-an-integer-power.md), for nonnegative powers of the real variable.
- [Variable-order neighbourhoods in the space of test functions](../../spaces-of-test-functions/variable-order-test-function-neighbourhoods.md): the order-zero bound controls integration against a polynomial on $I$.
- [The interval integral of the product rule](../../../real-functions/integration/integration-of-the-derivative-of-a-product/the-interval-integral-of-the-product-rule.md): all boundary terms vanish because the test and its derivatives vanish near the endpoints.

## Sources

- Michael Kunzinger, [*Theory of Distributions*](https://www.mat.univie.ac.at/~mike/teaching/ss19/distributions.pdf#page=48), University of Vienna, summer term 2019, §3.4, Theorem 3.4.4(ii), printed p. 42, and proof, p. 43; §3.1, Definition 3.1.1 and the iterated derivative formula, p. 27; §1.2, Theorem 1.2.3(i), p. 5 (distribution represented by a function) (not read; unverified).

## Related topics

- [A function with vanishing weak third derivative on $(0,1)$ is a.e. a polynomial of degree at most $2$ on $[0,1]$](../ae-eq-quadratic-of-integral-mul-iterated.md)
