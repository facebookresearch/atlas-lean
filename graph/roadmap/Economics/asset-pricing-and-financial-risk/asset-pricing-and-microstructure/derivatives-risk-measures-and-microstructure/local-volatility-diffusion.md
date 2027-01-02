# Local volatility diffusion

A local volatility diffusion is a risk-neutral price model whose instantaneous volatility is a deterministic function $\sigma(t,s)$ of calendar time and the current price. Under the boundedness and Lipschitz conditions below this one function, together with the spot price and the interest rate, determines all call prices and hence the whole implied volatility surface, wherever implied volatilities exist.

**Setting.** Fix a horizon $T^\ast>0$, a filtered probability space carrying a pricing measure $\mathbb{Q}$ and a one-dimensional $\mathbb{Q}$-Brownian motion $W$, a constant interest rate $r\in\mathbb{R}$, no dividends, and a measurable function $\sigma:[0,T^\ast]\times(0,\infty)\to(0,\infty)$.

**Definition (Local volatility diffusion).** A continuous adapted process $S$ with $S_0=s_0>0$ is a local volatility diffusion with local volatility $\sigma$ if $S_t>0$ for all $t$ and

$$
\mathrm{d}S_t=rS_t\,\mathrm{d}t+\sigma(t,S_t)S_t\,\mathrm{d}W_t,\qquad 0\le t\le T^\ast .
$$

**Conventions.** If $\sigma$ is bounded and $s\mapsto s\,\sigma(t,s)$ is locally Lipschitz uniformly in $t$, the equation has a unique strong solution, given by

$$
S_t=s_0\exp\Big(\int_0^t\big(r-\tfrac12\sigma(u,S_u)^2\big)\mathrm{d}u+\int_0^t\sigma(u,S_u)\,\mathrm{d}W_u\Big)>0,
$$

and the discounted price $e^{-rt}S_t$ is a true $\mathbb{Q}$-martingale. A constant $\sigma$ recovers the Black-Scholes model. Call prices are $C(T,K)=e^{-rT}\mathbb{E}_{\mathbb{Q}}[(S_T-K)^+]$ for $0<T\le T^\ast$ and $K>0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- B. Dupire, Pricing with a smile, Risk 7 (1994), 18-20; E. Derman and I. Kani, Riding on a smile, Risk 7 (1994), 32-39 (original local volatility models).
- Related record on state prices implied by the call surface, used to calibrate the local volatility: [D. T. Breeden and R. H. Litzenberger, Prices of state-contingent claims implicit in option prices, Journal of Business 51 (1978), 621-651](https://doi.org/10.1086/296025).
- Related record on Markovian projection onto local volatility: [I. Gyöngy, Mimicking the one-dimensional marginal distributions of processes having an Itô differential, Probability Theory and Related Fields 71 (1986), 501-516](https://doi.org/10.1007/bf00699039).
