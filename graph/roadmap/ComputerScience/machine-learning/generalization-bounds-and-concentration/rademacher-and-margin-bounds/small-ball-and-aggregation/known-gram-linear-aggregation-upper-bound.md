# Linear aggregation upper bound with a known Gram matrix

Let $n,d\ge 1$ be integers. Observe $n$ independent copies $(X_i,Y_i)$ of $(X,Y)$ in $\mathbb R^d\times\mathbb R$. The coordinates of $X$ are the predictors. Suppose the population Gram matrix $\Sigma=\mathbb E[XX^\top]$ is finite, invertible and known. For some $m>0$ suppose the conditional law of $Y$ given $X=x$ satisfies

$$
\sup_{x\in\mathbb R^d}\mathbb E[Y^2\mid X=x]\le m^2.
$$

For a predictor $g$ write $R(g)=\mathbb E[(g(X)-Y)^2]$, evaluated on a fresh pair. The projection estimate

$$
\widehat g(x)=\langle\widehat w,x\rangle,\qquad
\widehat w=\Sigma^{-1}\left(\frac1n\sum_{i=1}^n Y_i X_i\right)
$$

satisfies

$$
\mathbb E R(\widehat g)-\inf_{w\in\mathbb R^d}R(\langle w,\cdot\rangle)\le\frac{m^2d}{n}.
$$

The outer expectation is over the sample. The inverse is that of the population matrix, not the empirical one.

## Depends on

- [Model-selection, convex, and linear aggregation problems](statistical-aggregation-problems.md)
- [Expected risk](../../risk.md)
- [Independent random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Regular conditional distribution (kernel form)](../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Conditional expectation given a σ-field](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Expectation of a sample mean with a common mean](../../../../../Probability/laws-of-large-numbers/variance-of-the-sample-mean/integral-sample-mean.md)
- [Variance of the sample mean of i.i.d. samples](../../../../../Probability/laws-of-large-numbers/variance-of-the-sample-mean/variance-sample-mean-of-iid.md)
- The population excess-risk identity (2.2) and the second-moment bound for $Y\Sigma^{-1/2}X$ following (2.3).

## Sources

- J. Mourtada, T. Vaškevičius and N. Zhivotovskiy, [*Distribution-free robust linear regression*](https://content.ems.press/assets/public/full-texts/serials/msl/4/3/4180360/online/10.4171-msl-27.pdf), Mathematical Statistics and Learning 4 (2021), §1, (1.1), Assumption 1, p. 255, and §1.3, pp. 261–262 (sampling, risk and moment hypothesis); §2, pp. 263–264, (2.2)–(2.4) and footnote 1 (known Gram matrix, estimator and bound).
