# Breeden-Litzenberger state-price density from call prices

The second strike derivative of European call prices, scaled by the inverse discount factor and taken in the sense of distributions, is the risk-neutral law of the terminal price on the positive strikes. It is a density where the call price is twice continuously differentiable; call spreads and butterflies therefore price Arrow-Debreu claims.

**Setting.** Let $r$ be a constant rate, $T>0$, $\mathbb{Q}$ a pricing measure, and $S_T\ge0$ the terminal price with $\mathbb{E}_{\mathbb{Q}}[S_T]<\infty$. Call prices are $C(K)=e^{-rT}\mathbb{E}_{\mathbb{Q}}[(S_T-K)^+]$ for $K>0$.

**Theorem (Breeden and Litzenberger 1978).** The function $C$ is convex and nonincreasing on $(0,\infty)$, with right derivative

$$
\partial_K^+C(K)=-e^{-rT}\,\mathbb{Q}(S_T>K).
$$

Consequently the second distributional derivative of $C$ on $(0,\infty)$ equals $e^{-rT}$ times the law of $S_T$ restricted to $(0,\infty)$. In particular, if $C$ is twice continuously differentiable on an open interval $J\subset(0,\infty)$, then $S_T$ has a continuous density $q$ on $J$ and

$$
q(K)=e^{rT}\,\frac{\mathrm{d}^2C}{\mathrm{d}K^2}(K),\qquad K\in J .
$$

For $0<K_1<K_2$ the price of the digital claim $\mathbf{1}_{\{K_1<S_T\le K_2\}}$ is $\partial_K^+C(K_2)-\partial_K^+C(K_1)$.

## Depends on

- [Stochastic discount factor](../equilibrium-asset-pricing-and-sdf/stochastic-discount-factor.md)

## Proof depends on

None.

## Sources

- [D. T. Breeden and R. H. Litzenberger, Prices of state-contingent claims implicit in option prices, Journal of Business 51 (1978), 621-651](https://doi.org/10.1086/296025)
