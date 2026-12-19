# Exclusion of empirical minimizers by positive excess loss

Let $X$ have law $\mu$, let $Y$ be a square-integrable real response, and let $f^*$ be the unique
minimizer of $\mathbb E(f(X)-Y)^2$ in a class $\mathcal F$ of square-integrable real predictors.
Use fixed measurable representatives. On a realization $(X_i,Y_i)_{i=1}^N$ of $N\ge1$ independent
copies of $(X,Y)$, put

$$
\widehat R(f)=\frac1N\sum_{i=1}^N (f(X_i)-Y_i)^2.
$$

Suppose that for some $\rho>0$, every $f\in\mathcal F$ with $\|f-f^*\|_{L^2(\mu)}\ge\rho$ satisfies
$\widehat R(f)-\widehat R(f^*)>0$. Then every minimizer $\hat f$ of $\widehat R$ over $\mathcal F$
satisfies $\|\hat f-f^*\|_{L^2(\mu)}<\rho$. This does not assert that the empirical minimum is attained.

## Depends on

- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Independent random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Expected risk](../../risk.md)
- [Empirical risk](../../empirical-risk.md)
- [Empirical risk minimizer](../../../pac-learning/empirical-risk-minimization/is-erm.md)

## Proof depends on

None.

## Sources

- S. Mendelson, [*Learning without Concentration*](https://proceedings.mlr.press/v35/mendelson14.pdf), COLT 2014, PMLR 35, §1, PDF pp. 1–2 (sample and risks), and §4, pp. 8–9, the exclusion argument after (4.1).
- S. Mendelson, *Learning without Concentration*, [arXiv:1401.0304v2](https://arxiv.org/pdf/1401.0304v2) (2014), §3, p. 12, after (3.1).
