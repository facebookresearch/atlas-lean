# Mendelson's quadratic radius

Let $X_1,\ldots,X_N$ be independent draws from a probability measure $\mu$, with $N\ge 1$.
Independently of them, draw independent signs $\varepsilon_i$ uniform on $\{-1,1\}$.
For a class $H$ of real square-integrable functions with fixed measurable representatives, write
$\|h\|_2=(\int |h|^2\,d\mu)^{1/2}$ and $H_r=\{h\in H:\|h\|_2\le r\}$.
For each $r>0$ assume $H_r$ is nonempty and the supremum below is measurable. Set

$$
A_N(H,r)=\mathbb E\sup_{h\in H_r}\left|\frac1N\sum_{i=1}^N\varepsilon_i h(X_i)\right|.
$$

The expectation averages over both the sample and the signs. For $\kappa>0$ the quadratic radius is

$$
\beta_N(H,\kappa)=\inf\{r>0:A_N(H,r)\le\kappa r\}.
$$

For a class $\mathcal F$ of square-integrable predictors and a real square-integrable response $Y$,
let $f^*\in\mathcal F$ minimize $\mathbb E(f(X)-Y)^2$, where $X$ has law $\mu$.
Write $\beta_N^*(\kappa)=\beta_N(\{f-f^*:f\in\mathcal F\},\kappa)$; all these slices contain zero.
The supremum and $A_N(H,r)$ take values in $[0,\infty]$, and $A_N(H,r)=+\infty$ makes $r$ inadmissible.
The infimum is in $[0,\infty]$: it may be zero, and an empty set of admissible radii gives $+\infty$.

## Depends on

- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Independent random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Rademacher distribution](../../../../../Analysis/banach-spaces/geometry-of-banach-spaces/rademacher-type-and-cotype/rademacher-distribution.md)
- [Expected risk](../../risk.md)
- [Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Rademacher complexity](../../../../../Probability/high-dimensional-probability/uniform-laws-and-rademacher-complexity/rademacher-complexity.md) for the two-sided average, here with the nonnegative extended expectation, not a zero value for divergence.

## Proof depends on

None.

## Sources

- S. Mendelson, [*Learning without Concentration*](https://proceedings.mlr.press/v35/mendelson14.pdf), COLT 2014, PMLR 35, §1, PDF pp. 1–2 (sampling and localization), Definition 2.1, p. 4 (the centered radius), and Definition 5.1 with the following paragraph, p. 9 (the class form).
- S. Mendelson, *Learning without Concentration*, [arXiv:1401.0304v2](https://arxiv.org/pdf/1401.0304v2) (2014), Definition 2.1, p. 9, and Definition 5.2, p. 20.
