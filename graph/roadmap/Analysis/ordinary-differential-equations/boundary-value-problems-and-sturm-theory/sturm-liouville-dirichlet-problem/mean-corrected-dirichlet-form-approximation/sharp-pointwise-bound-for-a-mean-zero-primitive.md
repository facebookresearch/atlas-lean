# Sharp pointwise bound for a mean-zero primitive

Let $h\in L^2((0,\pi);\mathbb C)$ for Lebesgue measure, with $\int_0^\pi h(t)\,dt=0$. For $0\le x\le\pi$ its left primitive satisfies

$$\left|P_{0,h}(x)\right|^2=\left|\int_0^x h(t)\,dt\right|^2\le \frac{x(\pi-x)}{\pi}\,\|h\|_2^2.$$

For each interior $x$ the coefficient is attained by the nonzero function $h(t)=\mathbf 1_{(0,x)}(t)-x/\pi$. Both endpoint values of the primitive vanish.

## Depends on

- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Complex primitives with prescribed endpoints](complex-primitives-with-prescribed-endpoints.md)

## Proof depends on

- [Lebesgue measure of an open interval](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/open-interval.md)
- [$L^q\subseteq L^p$ for finite measures and $p\le q$](../../../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/mono-exponent.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Integrating the pointwise inner product](../../../../../MeasureTheory/lp-spaces/the-inner-product-of-square-integrable-functions/integrating-the-pointwise-inner-product.md)
- [Integral of a constant](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md)
- [$L^p$ membership under truncation to a set](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/indicators-in-lp-spaces/lp-membership-under-truncation-to-a-set.md)
- Integration of an indicator times a function (Mathlib, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_indicator_const`).

## Expansion

Pair $h$ with the indicator of $(0,x)$ minus its mean in the complex inner product, conjugate-linear in the first variable. Compute the squared norm of that centered indicator and check equality by substituting it for $h$.

## Sources

Derived here by Cauchy–Schwarz. For indicator integrals see Mathlib, [restriction to a set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Set.lean#L181-L183) and [integration of a constant on a set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Set.lean#L524-L526).
