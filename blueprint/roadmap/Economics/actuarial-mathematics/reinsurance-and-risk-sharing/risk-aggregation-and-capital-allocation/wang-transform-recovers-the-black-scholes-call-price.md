# The Wang transform recovers the Black–Scholes call price

Let $S_0, K, \sigma, T > 0$ and $\mu, r \in \mathbb R$, let $S_T = S_0 \exp\bigl((\mu - \sigma^2/2)T + \sigma\sqrt T\, Z\bigr)$ with $Z$ standard normal, and let $\lambda = (\mu - r)\sqrt T/\sigma$. Let $Y = \max(S_T - K, 0)$ be the payoff of a European call. Pricing $Y$ by the [Wang transform](wang-transform.md) with parameter $\lambda$, applied to the law of $S_T$, gives the [Black–Scholes price](../../../asset-pricing-and-financial-risk/part-01/black-scholes-formula/black-scholes-call.md):

$$e^{-rT} E^*[Y] = S_0\,\Phi(d_1) - K e^{-rT}\,\Phi(d_2), \qquad d_1 = \frac{\log(S_0/K) + (r + \sigma^2/2)T}{\sigma\sqrt T},\quad d_2 = d_1 - \sigma\sqrt T.$$

## Depends on

- [Wang transform](wang-transform.md): the pricing rule.
- [Black–Scholes price of a European call](../../../asset-pricing-and-financial-risk/part-01/black-scholes-formula/black-scholes-call.md): the right-hand side.

## Proof depends on

- [Wang transform of a lognormal price with the implied market price of risk](wang-transform-of-a-lognormal-price-with-the-implied-market-price-of-risk.md): with this $\lambda$, the transformed law of $S_T$ is the log-normal risk-neutral law $Q$.
- [Black–Scholes price as the discounted expected call payoff](../../../asset-pricing-and-financial-risk/part-01/black-scholes-formula/discounted-integral-call-risk-neutral-la.md): $e^{-rT}\int \max(x - K, 0)\, dQ(x)$ is the Black–Scholes price.

## Sources

- S. S. Wang, "A universal framework for pricing financial and insurance risks", *ASTIN Bulletin* 32(2):213–234, 2002, <https://doi.org/10.2143/AST.32.2.1027>, Part One, "Recovery of the Black–Scholes formula" (printed p. 220).
