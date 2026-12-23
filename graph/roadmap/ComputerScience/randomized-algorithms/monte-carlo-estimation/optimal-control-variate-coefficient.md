# The optimal control-variate coefficient

Let $f(X)$ and $h(X)$ be square-integrable real random variables on a probability space, and let $\theta$ be a real number. If $\operatorname{Var}(h(X)) > 0$, then a real number $\beta$ minimizes $b \mapsto \operatorname{Var}\big(f(X) - b(h(X) - \theta)\big)$ over $\mathbb{R}$ if and only if $\beta = \operatorname{Cov}(f(X), h(X))/\operatorname{Var}(h(X))$.

## Remarks

The source's claims beyond the statement above. In the source's control-variate method, the control variate $h(X)$ has a known mean, which plays the role of $\theta$.

The minimizing coefficient does not depend on $\theta$. Antithetic and common-random-number comparisons need a sign condition on the relevant covariance and are separate: see [Variance of antithetic sampling](antithetic-sampling.md) and [Variance of common random numbers](common-random-numbers.md).

## Sources

- A. B. Owen, *Monte Carlo Theory, Methods and Examples*, chapter 8 "Variance reduction", <https://artowen.su.domains/mc/>, §8.9
