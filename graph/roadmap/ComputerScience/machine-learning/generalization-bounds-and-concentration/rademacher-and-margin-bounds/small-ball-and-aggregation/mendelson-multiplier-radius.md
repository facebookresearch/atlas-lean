# Mendelson's multiplier radius

Let $N\ge 1$ and let $(X_i,Y_i)_{i=1}^N$ be independent copies of $(X,Y)$, where $X$ has law $\mu$
and $Y$ is real and square-integrable. Let $f^*$ minimize $\mathbb E(f(X)-Y)^2$ over a class $\mathcal F$
of real square-integrable predictors, using fixed measurable representatives. Write $\xi_i=f^*(X_i)-Y_i$.
Take independent uniform signs $\varepsilon_i\in\{-1,1\}$ independent of the sample.
For $s>0$ use the measurable supremum

$$
\phi_N(s)=\sup_{\substack{f\in\mathcal F\\\|f-f^*\|_{L^2(\mu)}\le s}}
\left|\frac1{\sqrt N}\sum_{i=1}^N\varepsilon_i\xi_i(f(X_i)-f^*(X_i))\right|.
$$

For $\gamma>0$ and $0<\delta<1$, the multiplier radius is

$$
\alpha_N^*(\gamma,\delta)=\inf\{s>0:\mathbb P(\phi_N(s)\le\gamma s^2\sqrt N)\ge 1-\delta\}.
$$

Here $\phi_N(s)$ takes values in $[0,\infty]$. The probability is over the joint draw of sample and signs. Each slice includes $f^*$.
The infimum in $[0,\infty]$ need not be positive and is $+\infty$ if no radius qualifies.

## Depends on

- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Independent random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Rademacher distribution](../../../../../Analysis/banach-spaces/geometry-of-banach-spaces/rademacher-type-and-cotype/rademacher-distribution.md)
- [Expected risk](../../risk.md)

## Proof depends on

None.

## Sources

- S. Mendelson, [*Learning without Concentration*](https://proceedings.mlr.press/v35/mendelson14.pdf), COLT 2014, PMLR 35, §1, PDF pp. 1–2 (risk and sample), Definition 2.1, p. 4, equation (2.1) and the next display (process and radius).
- S. Mendelson, *Learning without Concentration*, [arXiv:1401.0304v2](https://arxiv.org/pdf/1401.0304v2) (2014), §2.2, p. 11, equation (2.2) and the definition immediately below it.
