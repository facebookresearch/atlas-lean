# Wang transform of a lognormal price with the implied market price of risk

Let $S_0 > 0$, $\sigma > 0$, $T > 0$ and $\mu, r \in \mathbb R$, and let the price at time $T$ have the law of $S_T = S_0 \exp\bigl((\mu - \sigma^2/2)T + \sigma\sqrt T\, Z\bigr)$ with $Z$ standard normal. For $\lambda \in \mathbb R$ let $E^*_\lambda$ denote expectation under the [Wang transform](wang-transform.md) of the law of $S_T$ with parameter $\lambda$. For

$$\lambda = \frac{\mu - r}{\sigma}\sqrt T,$$

$e^{-rT} E^*_\lambda[S_T] = S_0$, and the transformed law is the [log-normal risk-neutral law](../../../asset-pricing-and-financial-risk/part-01/black-scholes-formula/risk-neutral-law.md) of the terminal price, the law of $S_0 \exp\bigl((r - \sigma^2/2)T + \sigma\sqrt T\, Z\bigr)$.

## Depends on

- [Wang transform](wang-transform.md): the transformed law and its mean.
- [Log-normal risk-neutral law of the terminal price](../../../asset-pricing-and-financial-risk/part-01/black-scholes-formula/risk-neutral-law.md): the target law.

## Proof depends on

- [The Wang transform preserves normal and lognormal laws](wang-transform-of-normal-and-lognormal-laws.md): $S_T = e^Y$ with $Y$ normal with mean $m = \log S_0 + (\mu - \sigma^2/2)T$ and variance $\sigma^2 T$, so the transformed law is that of $e^{Y'}$ with $Y'$ normal with mean $m - \lambda\sigma\sqrt T$ and variance $\sigma^2 T$.
- [Mean of the log-normal distribution](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/log-normal-distribution/integral-id-log-normal-measure.md): $E^*_\lambda[S_T] = \exp(m - \lambda\sigma\sqrt T + \sigma^2 T/2)$ $= S_0 \exp\bigl(\mu T - \lambda\sigma\sqrt T\bigr)$. This equals $S_0 e^{rT}$ exactly when $\mu T - \lambda\sigma\sqrt T = rT$, that is $\lambda = (\mu - r)\sqrt T/\sigma$; then the mean of $Y'$ is $\log S_0 + (r - \sigma^2/2)T$.

## Sources

- S. S. Wang, "A universal framework for pricing financial and insurance risks", *ASTIN Bulletin* 32(2):213–234, 2002, <https://doi.org/10.2143/AST.32.2.1027>, Part One, equations (5) and (6) and the display after (6) (printed pp. 219–220).
