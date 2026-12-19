# Taylor lower bound for empirical excess loss

Let $\ell:\mathbb R\to\mathbb R$ be smooth and even, increasing on $[0,\infty)$, with $\ell(0)=0$.
For a pair $(X,Y)$ with real response and a class $\mathcal F$ of measurable real predictors, suppose
$f^*\in\mathcal F$ uniquely minimizes $\mathbb E\ell(f(X)-Y)$ over the class. Put $\xi=f^*(X)-Y$.
For every $f\in\mathcal F$, assume $\ell'(\xi)(f(X)-f^*(X))$ is integrable and

$$
m_f=\mathbb E[\ell'(\xi)(f(X)-f^*(X))]\ge0.
$$

For a sample of $N\ge1$ independent copies $(X_i,Y_i)$ and each $f\in\mathcal F$, write
$\xi_i=f^*(X_i)-Y_i$ and $d_i=f(X_i)-f^*(X_i)$. There are points $z_i$ in the closed intervals
with endpoints $\xi_i$ and $\xi_i+d_i$ (thus $z_i=\xi_i$ when $d_i=0$) such that

$$
\frac1N\sum_{i=1}^N\bigl(\ell(\xi_i+d_i)-\ell(\xi_i)\bigr)
\ge \frac1N\sum_{i=1}^N\ell'(\xi_i)d_i-m_f
+\frac1{2N}\sum_{i=1}^N\ell''(z_i)d_i^2.
$$

## Depends on

- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Independent random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md) for the integrable first-order term.
- [Expected risk](../../risk.md)
- [Empirical risk](../../empirical-risk.md)
- [Smooth Functions](../../../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/taylor-s-theorem-in-several-variables/smooth-functions.md)
- [Fréchet derivative at a point](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Taylor's theorem with the Lagrange remainder](../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)

## Sources

- S. Mendelson, [*Learning without Concentration*](https://proceedings.mlr.press/v35/mendelson14.pdf), COLT 2014, PMLR 35, §7, PDF p. 12, Assumption 7.1 and the Taylor estimate (7.1).
- S. Mendelson, *Learning without Concentration*, [arXiv:1401.0304v2](https://arxiv.org/pdf/1401.0304v2) (2014), §7, pp. 31–32, Assumption 7.1 and (7.1).
- S. Mendelson, *Learning without Concentration for General Loss Functions*, [arXiv:1410.3192v1](https://arxiv.org/pdf/1410.3192v1) (2014), Definition 1.1, p. 1 (monotonicity on the positive half-line), and §2, p. 16 (smooth loss expansion).
