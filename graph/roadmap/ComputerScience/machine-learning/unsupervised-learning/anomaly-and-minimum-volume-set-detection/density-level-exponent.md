# Density exponent at a level

Let $\mu$ be a probability measure on a measurable space $X$ and let $h:X\to[0,\infty)$
be measurable with $\int_X h\,d\mu=1$. For $\rho>0$ and $0\le q\le\infty$, the density
$h$ has **$\rho$-exponent $q$** if there are constants $C>0$ and $0<t_0<1$ such that

$$
\mu\{x:|h(x)-\rho|\le t\}\le C t^q\qquad(0<t<t_0).
$$

At $q=\infty$ the power means its limit as the exponent tends to infinity, namely zero
for $0<t<1$.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

None.

## Sources

- I. Steinwart, D. Hush and C. Scovel, [*A classification framework for anomaly detection*](https://jmlr.org/papers/volume6/steinwart05a/steinwart05a.pdf), Journal of Machine Learning Research 6 (2005), §2, Definition 8, (3), p. 217.
