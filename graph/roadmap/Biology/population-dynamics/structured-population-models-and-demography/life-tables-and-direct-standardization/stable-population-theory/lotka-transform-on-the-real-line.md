# Shape of the Lotka transform without an age cutoff

Let $\varphi\ge 0$ be measurable on $[0,\infty)$, not almost everywhere zero, with all exponential moments finite. Its Lotka transform

$$
f(s)=\int_0^\infty e^{-sa}\varphi(a)\,da
$$

is continuous and strictly decreasing on $\mathbb R$, and

$$
\lim_{s\to-\infty}f(s)=+\infty,\qquad \lim_{s\to+\infty}f(s)=0.
$$

## Depends on

- [Exponential integrability of net maternity](net-maternity-exponential-moments.md)
- [Lotka transform](../../matrix-population-models/char-fun.md)

## Proof depends on

- [A nonnegative function with integral zero vanishes almost everywhere](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md)
- [Monotone convergence for nonnegative integrals](../../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)
- [Monotonicity of the nonnegative integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md)
- [Additivity of the integral of integrable functions](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Lebesgue measure of a closed interval](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/closed-interval.md)
- [Decaying exponential tends to zero](../../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/tendsto-exp-neg-mul.md)
- [Dominated convergence along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Net maternity on a bounded reproductive span](../../matrix-population-models/is-net-maternity.md)
- [Restriction of the transform to an age set](../../matrix-population-models/char-fun-indicator.md)
- [Shape of the transform for a bounded reproductive span](../../matrix-population-models/char-fun-shape.md)
- [Monotonicity of the integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)

## Expansion

Separate strict decrease and the limit at $-\infty$ from continuity and the limit at $+\infty$, keeping the same moment condition in both statements.

## Sources

- ATLAS, `library/Domains/Biology/Ecology/LotkaCharacteristicRoot.lean`, `charFun` and `IsNetMaternity.integrable_exp`, for the transform and moment condition (conventions only). The result without a last reproductive age is derived here.
