# For a continuous real density of mean zero on a circle, the set where it is positive has the largest signed mass, and no continuous test function bounded by one attains the integral of its absolute value when it changes sign and its zero set has empty interior

Let $\mathbb T=\mathbb R/2\pi\mathbb Z$ with its uniform probability measure $m=d\theta/(2\pi)$, and let $f:\mathbb T\to\mathbb R$ be continuous with $\int f\,dm=0$. Write $f^+=\max(f,0)$.

**Lemma.**

1. For every Borel set $E\subseteq\mathbb T$, $\bigl|\int_Ef\,dm\bigr|\le\int f^+\,dm=\int_{\{f>0\}}f\,dm$, so $E=\{f>0\}$ attains the largest value of $\bigl|\int_Ef\,dm\bigr|$.
2. If $f$ takes both signs and its zero set $\{f=0\}$ has empty interior, then $\bigl|\int gf\,dm\bigr|<\int|f|\,dm$ for every continuous $g:\mathbb T\to\mathbb R$ with $\sup|g|\le1$.

If $f=0$, both sides of each statement are $0$.

## Depends on

- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md), for the uniform measure $m$ and Borel sets of the circle.

## Proof depends on

- [Monotonicity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md), for $\int_Ef\le\int f^+$ and $-\int_Ef\le\int f^-$, and for $\pm\int gf\le\int|f|$.
- [Integral of a nonnegative integrable function](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md) and [A nonnegative function with integral zero vanishes almost everywhere](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md), for almost-everywhere vanishing of a nonnegative function with zero integral.
- [Continuous functions equal almost everywhere agree everywhere](../../../MeasureTheory/measures/regular-measures/supports-and-positivity-of-measures/equality-of-continuous-functions-almost-everywhere.md), for continuous equality from almost-everywhere equality.
- Every nonempty open arc has positive $m$-measure, and the circle is connected (plain text).

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
