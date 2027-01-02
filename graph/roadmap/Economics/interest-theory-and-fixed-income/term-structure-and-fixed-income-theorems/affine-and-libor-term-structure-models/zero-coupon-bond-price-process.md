# Zero-coupon bond price process

The zero-coupon bond price process gives, for each maturity, the arbitrage-free time-$t$ price of one unit of currency paid at that maturity, as the conditional risk-neutral expectation of the discount factor accumulated along the short rate.

**Setting.** Fix $T^\ast>0$ and a filtered probability space $(\Omega,\mathcal{F},(\mathcal{F}_t),\mathbb{Q})$ satisfying the usual conditions, where $\mathbb{Q}$ is an equivalent martingale measure for the money-market numeraire $B_t=\exp\big(\int_0^t r_s\,\mathrm{d}s\big)$. The short rate $r$ is progressively measurable with $\int_0^{T^\ast}|r_s|\,\mathrm{d}s<\infty$ almost surely and $\mathbb{E}_{\mathbb{Q}}\big[\exp\big(-\int_0^T r_s\,\mathrm{d}s\big)\big]<\infty$ for every $T\in[0,T^\ast]$; this holds when $r$ is bounded below by a deterministic constant.

**Definition (Zero-coupon bond price).** For $0\le t\le T\le T^\ast$,

$$
P(t,T)=\mathbb{E}_{\mathbb{Q}}\Big[\exp\Big(-\int_t^T r_s\,\mathrm{d}s\Big)\,\Big|\,\mathcal{F}_t\Big].
$$

**Conventions.** $P(T,T)=1$ and $P(t,T)>0$. For fixed $T$, the discounted price $P(t,T)/B_t$ is a $\mathbb{Q}$-martingale on $[0,T]$. The yield is $y(t,T)=-\ln P(t,T)/(T-t)$ for $t<T$, and the instantaneous forward rate is $f(t,T)=-\partial_T\ln P(t,T)$ whenever this derivative exists, and then $r_t=f(t,t)$ under regularity that justifies differentiating the conditional expectation, for example for bounded continuous rates; path continuity alone is not enough.

## Depends on

- [Equivalent martingale measure](../../../asset-pricing-and-financial-risk/asset-pricing-and-microstructure/arbitrage-ftap-and-martingale-duality/equivalent-martingale-measure.md)

## Proof depends on

None.

## Sources

- Short-rate bond pricing as a risk-neutral expectation: [O. Vasicek, An equilibrium characterization of the term structure, Journal of Financial Economics 5 (1977), 177-188](https://doi.org/10.1016/0304-405x(77)90016-2).
- General equilibrium version: [J. C. Cox, J. E. Ingersoll Jr. and S. A. Ross, A theory of the term structure of interest rates, Econometrica 53 (1985), 385-407](https://doi.org/10.2307/1911242).
