# Delta hedging replicates the European call at maturity

Let $(\Omega, \mathcal F, (\mathcal F_t)_{t \ge 0}, \mathbb P)$ be a filtered probability space and $W$ a real $(\mathcal F_t)$-Brownian motion: adapted, with continuous paths, $W_0 = 0$, and each increment $W_t - W_s$ ($s \le t$) independent of $\mathcal F_s$ with law $\mathcal N(0, t - s)$. Fix $\mu \in \mathbb R$, $r > 0$, $\sigma > 0$, $S_0 > 0$, a strike $K > 0$ and a maturity $T > 0$. The stock price is $S_t = S_0 \exp\bigl((\mu - \sigma^2/2) t + \sigma W_t\bigr)$, the bond price is $e^{rt}$, and $\widetilde S_t = e^{-rt} S_t$ is the discounted stock price.

For $0 \le t < T$ let $C(t, s)$ be the [Black–Scholes call price](../black-scholes-formula/black-scholes-call.md) with spot $s > 0$, strike $K$, interest rate $r$, volatility $\sigma$ and time to maturity $T - t$, and let $\Delta_t = \partial_s C(t, S_t) = \Phi\bigl(d_1(t, S_t)\bigr)$ be the [Black–Scholes delta](black-scholes-delta.md) along the stock price, with $d_1(t, s) = \bigl(\log(s/K) + (r + \sigma^2/2)(T-t)\bigr) / (\sigma\sqrt{T-t})$ and $\Phi$ the standard normal cumulative distribution function; put $\Delta_T = 0$ (the value at the single time $T$ changes none of the integrals below). Consider the strategy that holds $\Delta_t$ shares of stock and $\eta_t = e^{-rt}\bigl(C(t, S_t) - \Delta_t S_t\bigr)$ units of the bond at time $t < T$, with value $V_t = C(t, S_t)$. Then:

1. $0 \le \Delta_t \le 1$ for $0 \le t < T$, and $V_t = C(t, S_t) \ge 0$.
2. The discounted gains up to maturity,

    $$\int_0^T \Delta_u\,d\widetilde S_u := (\mu - r)\int_0^T \Delta_u \widetilde S_u\,du + \sigma\int_0^T \Delta_u \widetilde S_u\,dW_u,$$

    are defined, the first integral pathwise and the second as a [localized Itô integral](../../../../Probability/stochastic-calculus/it-integral/localized-ito-integral-and-integrals-up-to-stopp.md).
3. Almost surely, $V_T := \lim_{t \uparrow T} C(t, S_t)$ exists and equals the call payoff $(S_T - K)^+$, and

    $$e^{-rT}\,(S_T - K)^+ = C(0, S_0) + \int_0^T \Delta_u\,d\widetilde S_u .$$

So the strategy, which is [self-financing before maturity](delta-hedge-is-self-financing-before-maturity.md), replicates the call payoff at maturity, starting from the initial cost $C(0, S_0)$.

## Depends on

- [Black–Scholes price of a European call](../black-scholes-formula/black-scholes-call.md)
- [Black–Scholes delta of a call option](black-scholes-delta.md)
- [Localized Itô integral and integrals up to stopping times](../../../../Probability/stochastic-calculus/it-integral/localized-ito-integral-and-integrals-up-to-stopp.md)
- [The delta hedge of a European call is self-financing before maturity](delta-hedge-is-self-financing-before-maturity.md)

## Proof depends on

- [Bounds on the Black–Scholes call price](../black-scholes-put-price-parity-and-bounds/black-scholes-call-bounds.md): $C(t, s) \ge 0$.
- [The spot derivative of the Black–Scholes call price is Φ(d₁)](has-deriv-at-black-scholes-call-s0.md): $0 \le \partial_s C(t, s) = \Phi(d_1) \le 1$, so $|C(t, x) - C(t, y)| \le |x - y|$ by the mean value theorem.
- [The Black–Scholes call price tends to the call payoff at maturity](black-scholes-call-tends-to-the-payoff-at-maturity.md): with the previous item, $|C(t, S_t) - (S_T - K)^+| \le |S_t - S_T| + |C(t, S_T) - (S_T - K)^+| \to 0$ as $t \uparrow T$, by continuity of the paths of $S$.
- [Localized Itô integral and integrals up to stopping times](../../../../Probability/stochastic-calculus/it-integral/localized-ito-integral-and-integrals-up-to-stopp.md): $0 \le \Delta \le 1$ by item 1 and $\widetilde S$ has continuous paths on the compact interval $[0, T]$, so $\Delta \widetilde S$ is pathwise bounded on $[0, T]$, with $\sup_{[0, T]} |\Delta \widetilde S| \le \sup_{[0, T]} \widetilde S < \infty$. The time integrals up to $t$ then tend to the one up to $T$ as $t \uparrow T$ by dominated convergence, and the localized Itô integral up to $t$ tends to the one up to $T$ because its paths are continuous. Letting $t \uparrow T$ in the identity of the self-financing page gives item 3.

## Sources

- N. Privault, *Notes on Stochastic Finance*, version of 2 May 2026, Chapter 7, <https://personal.ntu.edu.sg/nprivault/MA5182/martingale-pricing-hedging.pdf>, Section 7.5: the self-financing hedge with $V_T = C$ and $\widetilde V_t = V_0 + \int_0^t \xi_u\,d\widetilde S_u$ for $0 \le t \le T$, Proposition 7.10, pp. 293–294; its form $\xi_t = \partial_x C(t, S_t)$ for a vanilla payoff, Proposition 7.11, p. 295; the call case, Corollary 7.12, p. 296, and Proposition 7.13, p. 297, with the holdings (7.42)–(7.43), pp. 297–298. Chapter 6, <https://personal.ntu.edu.sg/nprivault/MA5182/black-scholes-pde.pdf>: the Delta lies in $[0, 1]$, (6.17), Proposition 6.4, p. 240. Chapter 7, the risk-neutral measure: $\widehat B_t = W_t + (\mu - r)t/\sigma$ (with $W$ the source's $B$) is a Brownian motion under $\mathbb P^*$ and $d\widetilde S_t = (\mu - r)\widetilde S_t\,dt + \sigma\widetilde S_t\,dW_t = \sigma\widetilde S_t\,d\widehat B_t$, (7.14)–(7.16), p. 284; $\mathbb P^*$ is equivalent to $\mathbb P$ (the same null events), with (7.19), p. 285; the call price as the discounted conditional expectation of the nonnegative payoff, (7.24), Proposition 7.6, p. 289. Chapter 6: the terminal value of the call formula, Exercise 6.4 a) ii), p. 265. Chapter 5, <https://personal.ntu.edu.sg/nprivault/MA5182/continuous-time-model.pdf>: the self-financing condition as the discounted gains identity, Lemma 5.14, pp. 214–215. The hypothesis $r > 0$ is the source's (Section 5.4, (5.16), p. 213).
- N. Privault, *Introduction to Stochastic Finance with Market Examples*, 2nd edition, Chapman & Hall/CRC, 2022, the published edition of the notes above (not read; unverified)
- F. Black and M. Scholes, "The pricing of options and corporate liabilities", *Journal of Political Economy* 81(3):637–654, 1973, for the hedge and the option price (not read; unverified)
- S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*, Springer, 2004, Section 4.5, for the Black–Scholes–Merton equation and the delta hedge (not read; unverified)
