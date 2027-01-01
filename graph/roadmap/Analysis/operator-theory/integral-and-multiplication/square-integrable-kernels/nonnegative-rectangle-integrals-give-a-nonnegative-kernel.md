# A locally integrable function on $\mathbb R^n\times\mathbb R^n$ with a real nonnegative integral over every product of bounded measurable sets is real and nonnegative almost everywhere

Let $n\ge1$ and let $K:\mathbb R^n\times\mathbb R^n\to\mathbb C$ be locally integrable for product Lebesgue measure.

**Lemma.** If $\int_{E\times F}K(x,y)\,dx\,dy$ is real and nonnegative for all bounded measurable $E,F\subseteq\mathbb R^n$, then $K(x,y)$ is real and nonnegative for almost every $(x,y)$.

It suffices to test, for all centres $x,y\in\mathbb R^n$ and every common radius $r>0$, the products of the closed cubes $E=\prod_i[x_i-r,x_i+r]$ and $F=\prod_i[y_i-r,y_i+r]$.

## Depends on

- [Lebesgue measure on $\mathbb R^n$](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-rn.md), for product Lebesgue measure.
- [Integrability near every point of a subset](../../../../MeasureTheory/integration/bochner-integration-and-integrability/local-integrability-along-a-set/integrability-near-every-point-of-a-subset.md), for local integrability of $K$.

## Proof depends on

- [Lebesgue differentiation theorem for doubling measures](../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-differentiation-theorem/ae-tendsto-average.md), on $\mathbb R^{2n}$ with the maximum norm, for almost-everywhere convergence of averages over shrinking closed balls.
- Closed balls of the maximum norm on $\mathbb R^{2n}$ are products of two closed cubes with the same half-side (plain text).
- [Lebesgue measure of a closed interval](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/closed-interval.md) and [Outer measure of a Cartesian rectangle](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/rectangle-product-measure.md), for the volume of these balls.
- [Measurable representative for a countably generated target](../../../../MeasureTheory/measures/completion-of-measures-and-null-measurable-sets/measurable-function-version.md), for a Borel representative of $K$ equal to it almost everywhere.

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
