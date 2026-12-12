# Heath–Jarrow–Morton No-Arbitrage Drift Condition

Work in a forward-rate model with drift $\alpha(t,T)$ and $\mathbb{R}^d$-valued volatility $\sigma_f(t,T)$ driven by the Brownian motion $W$, and assume $\alpha$ and $\sigma_f$ are bounded and continuous in $T$. Write

$$
\sigma^*(t,T)=\int_t^T\sigma_f(t,u)\,du
$$

for the integrated volatility.

**Theorem (Heath, Jarrow and Morton, 1992).** Let $\varphi$ be a bounded progressively measurable $\mathbb{R}^d$-valued process and define the probability measure $Q$ on $\mathcal{F}_\tau$ by

$$
\frac{dQ}{dP}=\exp\Bigl(\int_0^\tau\varphi_s\cdot dW_s-\frac{1}{2}\int_0^\tau|\varphi_s|^2\,ds\Bigr).
$$

Then every discounted bond price $p(t,T)/B(t)$ is a $Q$-martingale if and only if the forward-rate drift satisfies the drift condition

$$
\alpha(t,T)=\sigma_f(t,T)\cdot\bigl(\sigma^*(t,T)-\varphi_t\bigr)\qquad\text{for all }T\in[t,\tau],
$$

for almost every $t$, almost surely. In that case $W^Q_t=W_t-\int_0^t\varphi_s\,ds$ is a $Q$-Brownian motion and, under $Q$,

$$
df(t,T)=\sigma_f(t,T)\cdot\sigma^*(t,T)\,dt+\sigma_f(t,T)\cdot dW^Q_t,
$$

so that the arbitrage-free dynamics of the forward-rate curve under the martingale measure are determined by the initial curve and the volatility alone. The process $\varphi$ plays the role of the market price of risk, which does not depend on the maturity $T$.

## Depends on

- [Continuous-Time Portfolio and Forward-Rate Models](continuous-time-portfolio-and-forward-rate-model.md)

## Proof depends on

- [Continuous-Time Portfolio and Forward-Rate Models](continuous-time-portfolio-and-forward-rate-model.md)
- [Girsanov Change of Measure for Bounded Drift](../../../../Probability/stochastic-calculus/it-s-formula/girsanov-change-of-measure-for-bounded-drift.md)

## Proof route

Integrating the forward-rate dynamics over $u\in[t,T]$ and exchanging the order of integration by the stochastic Fubini theorem gives

$$
\frac{dp(t,T)}{p(t,T)}=\Bigl(r(t)-\alpha^*(t,T)+\tfrac{1}{2}|\sigma^*(t,T)|^2\Bigr)dt-\sigma^*(t,T)\cdot dW_t,
$$

where $\alpha^*(t,T)=\int_t^T\alpha(t,u)\,du$. By Girsanov's theorem for the bounded drift $\varphi$, the process $W^Q$ is a $Q$-Brownian motion, and substituting $dW_t=dW^Q_t+\varphi_t\,dt$ shows that the discounted bond price has $Q$-drift $-\alpha^*+\frac{1}{2}|\sigma^*|^2-\sigma^*\cdot\varphi$ per unit of price. Since $\sigma^*$ is bounded, the discounted bond price is a stochastic exponential of a bounded integrand and hence a true $Q$-martingale exactly when this drift vanishes for almost every $t$; this is the identity

$$
\alpha^*(t,T)=\tfrac{1}{2}|\sigma^*(t,T)|^2-\sigma^*(t,T)\cdot\varphi_t\qquad\text{for all }T\in[t,\tau].
$$

Differentiating in $T$, which is allowed by continuity in $T$, gives the drift condition, and integrating the drift condition in $T$ gives back the identity.

## Sources

- David Heath, Robert Jarrow, and Andrew Morton, "Bond Pricing and the Term Structure of Interest Rates: A New Methodology for Contingent Claims Valuation", *Econometrica* 60(1):77–105, 1992, [doi:10.2307/2951677](https://doi.org/10.2307/2951677).
