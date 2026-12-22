# The Wang transform preserves normal and lognormal laws

Let $\lambda \in \mathbb R$ and let $F^*$ be the [Wang transform](wang-transform.md) with parameter $\lambda$ of a distribution function $F$.

- If $F$ is the normal distribution function with mean $\mu$ and variance $\sigma^2$, $\sigma > 0$, then $F^*$ is the normal distribution function with mean $\mu - \lambda\sigma$ and variance $\sigma^2$.
- If $F$ is the distribution function of $e^Y$ with $Y$ normal with mean $\mu$ and variance $\sigma^2$, $\sigma > 0$, then $F^*$ is the distribution function of $e^{Y'}$ with $Y'$ normal with mean $\mu - \lambda\sigma$ and variance $\sigma^2$.

## Depends on

- [Wang transform](wang-transform.md): the transform.
- [Log-normal distribution](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/log-normal-distribution/log-normal-measure.md): the law of $e^Y$ for normal $Y$.

## Proof depends on

- [Cdf gaussian Real eq std](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/continuity-of-the-gaussian-cdf/cdf-gaussian-real-eq-std.md): the normal distribution function with mean $\mu$ and variance $\sigma^2$ is $x \mapsto \Phi((x - \mu)/\sigma)$.
- [The quantile inverts a strictly increasing distribution function](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/cdf-quantile-cdf-of-strict-mono.md): $\Phi$ is strictly increasing, so $\Phi^{-1}(\Phi(z)) = z$ for every real $z$. With $F(x) = \Phi((x - \mu)/\sigma)$ this gives $F^*(x) = \Phi\bigl((x - \mu)/\sigma + \lambda\bigr)$ $= \Phi\bigl((x - (\mu - \lambda\sigma))/\sigma\bigr)$, the normal distribution function with mean $\mu - \lambda\sigma$ and variance $\sigma^2$. For the lognormal case, $F(x) = 0$ for $x \le 0$ and $F(x) = \mathbb P(Y \le \ln x) = \Phi((\ln x - \mu)/\sigma)$ for $x > 0$, since $\exp$ is increasing; the same computation for $x > 0$, and $F^*(x) = 0$ where $F(x) = 0$, give the distribution function of $e^{Y'}$.
- [Strict Mono cdf gaussian Real](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/continuity-of-the-gaussian-cdf/strict-mono-cdf-gaussian-real.md): the standard normal distribution function is strictly increasing.

## Sources

- S. S. Wang, "A universal framework for pricing financial and insurance risks", *ASTIN Bulletin* 32(2):213–234, 2002, <https://doi.org/10.2143/AST.32.2.1027>, printed p. 216 (preservation of normal and lognormal distributions under transform (1)).
