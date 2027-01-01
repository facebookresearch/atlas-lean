# Weighted error of cutting off an approximant

Let $a<b$, $0<4\delta<b-a$ and $r:[a,b]\to(0,\infty)$ be continuous with $r\le R$. Suppose continuous complex functions $f,P$ satisfy $|f|\le M$ and $|f-P|\le\eta$ on $[a,b]$. Let $\chi:[a,b]\to[0,1]$ be continuous and equal to one on $[a+2\delta,b-2\delta]$. Then

$$
\int_a^b |f(x)-\chi(x)P(x)|^2r(x)\,dx
\le R\big((b-a)\eta^2+4\delta M^2\big).
$$

The estimate uses a bound for $f$, not a separate bound for the approximant or its derivatives.

## Depends on

- [Continuous map](../../../../../Topology/topological-spaces/continuous-map.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Monotonicity of the integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)
- [Additivity of the integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Integral of a constant](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md)
- [Lebesgue measure of a half-open interval](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure-of-a-half-open-interval.md)

## Expansion

Write the error as a convex combination of $f$ and $f-P$. Bound it by $\eta$ on the middle interval and by $\max(M,\eta)$ on the two end intervals.

## Sources

Derived here. For the density result see Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, §5.4, Lemma 5.8, p. 156.
