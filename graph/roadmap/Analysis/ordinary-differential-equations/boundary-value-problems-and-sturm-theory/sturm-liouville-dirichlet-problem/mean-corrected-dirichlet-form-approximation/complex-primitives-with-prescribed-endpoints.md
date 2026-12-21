# Complex primitives with prescribed endpoints

Let $a<b$ be real, let $u,v\in\mathbb C$ and let $h\in L^1((a,b);\mathbb C)$ for Lebesgue measure. For any measurable representative $g$ of $h$, put

$$P_{u,h}(x)=u+\int_a^x g(t)\,dt,\qquad a\le x\le b.$$

The integral is over $(a,x)$, empty when $x=a$. The function $P_{u,h}$ is independent of the representative at every point of $[a,b]$. It is the unique absolutely continuous function $F:[a,b]\to\mathbb C$ with $F(a)=u$ and $F'(x)=g(x)$ for almost every $x\in(a,b)$, where the derivative is with respect to the real variable. The additional condition $F(b)=v$ is attainable exactly when

$$\int_a^b g(t)\,dt=v-u.$$

## Depends on

- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Lebesgue measure of an open interval](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/open-interval.md)
- [Agreement on a measurable integration set](../../../../../MeasureTheory/integration/bochner-integration-and-integrability/almost-everywhere-congruence-for-set-integrals/agreement-on-a-measurable-integration-set.md)
- [Norm of an integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Dominated convergence theorem](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Almost-everywhere differentiation of indefinite integrals for every starting point](../../../../real-functions/differential-calculus/almost-everywhere-differentiability/almost-everywhere-differentiation-of-indefinite/one-full-measure-set-works-for-every-starting-po.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)

## Related results

- [Lebesgue differentiation theorem for doubling measures](../../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-differentiation-theorem/ae-tendsto-average.md)
- Mathlib: [absolute continuity of the real indefinite integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/AbsolutelyContinuous.lean#L451-L453 "IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral") and [almost-everywhere differentiation on a bounded interval for real Banach space targets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/LebesgueDifferentiationThm.lean#L67-L69 "IntervalIntegrable.ae_hasDerivAt_integral").

## Sources

- The two-endpoint criterion and primitive formula are derived here.
- For the indefinite integral and derivative conventions only: Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §2.7, (2.117)–(2.120), p. 95, and (2.122), p. 96 (not read; unverified).
