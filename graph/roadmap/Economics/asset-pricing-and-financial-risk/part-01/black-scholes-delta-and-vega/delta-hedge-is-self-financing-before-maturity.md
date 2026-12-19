# The delta hedge of a European call is self-financing before maturity

Let $(\Omega, \mathcal F, (\mathcal F_t)_{t \ge 0}, \mathbb P)$ be a filtered probability space and $W$ a real $(\mathcal F_t)$-Brownian motion: adapted, with continuous paths, $W_0 = 0$, and each increment $W_t - W_s$ ($s \le t$) independent of $\mathcal F_s$ with law $\mathcal N(0, t - s)$. Fix $\mu \in \mathbb R$, $r > 0$, $\sigma > 0$, $S_0 > 0$, a strike $K > 0$ and a maturity $T > 0$. The stock price is $S_t = S_0 \exp\bigl((\mu - \sigma^2/2) t + \sigma W_t\bigr)$, the bond price is $e^{rt}$, and $\widetilde S_t = e^{-rt} S_t$ is the discounted stock price.

For $0 \le t < T$ and $s > 0$ let $C(t, s)$ be the [Black–Scholes call price](../black-scholes-formula/black-scholes-call.md) with spot $s$, strike $K$, interest rate $r$, volatility $\sigma$ and time to maturity $T - t$, and let

$$\Delta_t = \frac{\partial C}{\partial s}(t, S_t) = \Phi\bigl(d_1(t, S_t)\bigr),\qquad d_1(t, s) = \frac{\log(s/K) + (r + \sigma^2/2)(T-t)}{\sigma\sqrt{T-t}},$$

be the [Black–Scholes delta](black-scholes-delta.md) along the stock price, where $\Phi$ is the standard normal cumulative distribution function. The strategy that holds $\Delta_t$ shares of stock and $\eta_t = e^{-rt}\bigl(C(t, S_t) - \Delta_t S_t\bigr)$ units of the bond at time $t$ has value $V_t = \eta_t e^{rt} + \Delta_t S_t = C(t, S_t)$, and, almost surely, for every $t \in [0, T)$,

$$e^{-rt}\,C(t, S_t) = C(0, S_0) + \int_0^t \Delta_u\,d\widetilde S_u,\qquad \int_0^t \Delta_u\,d\widetilde S_u := (\mu - r)\int_0^t \Delta_u \widetilde S_u\,du + \sigma\int_0^t \Delta_u \widetilde S_u\,dW_u,$$

where the first integral is a pathwise Lebesgue integral and the second is the [localized Itô integral](../../../../Probability/stochastic-calculus/it-integral/localized-ito-integral-and-integrals-up-to-stopp.md). The definition of $\int \Delta\,d\widetilde S$ matches $d\widetilde S_u = (\mu - r)\widetilde S_u\,du + \sigma\widetilde S_u\,dW_u$. This discounted gains identity is the self-financing condition of the strategy on $[0, t]$. At $t = 0$ both sides equal $C(0, S_0)$.

## Depends on

- [Black–Scholes price of a European call](../black-scholes-formula/black-scholes-call.md)
- [Black–Scholes delta of a call option](black-scholes-delta.md)
- [Localized Itô integral and integrals up to stopping times](../../../../Probability/stochastic-calculus/it-integral/localized-ito-integral-and-integrals-up-to-stopp.md)

## Proof depends on

- [The Black–Scholes call price solves the Black–Scholes PDE](black-scholes-call-solves-the-black-scholes-pde.md): the function $f(u, x) = e^{-ru} C(u, x)$ satisfies $\partial_u f + \mu x\,\partial_x f + \frac12\sigma^2 x^2\,\partial_x^2 f = e^{-ru}(\mu - r)\,x\,\partial_x C$ on $[0, T) \times (0, \infty)$.
- [The spot derivative of the Black–Scholes call price is Φ(d₁)](has-deriv-at-black-scholes-call-s0.md): with maturity $T - t$, it identifies $\partial_s C(t, S_t)$ with $\Phi(d_1(t, S_t))$.
- [Itô processes and their quadratic variation](../../../../Probability/stochastic-calculus/it-s-formula/ito-processes-and-their-quadratic-variation.md): $S$ is the Itô process $S_t = S_0 + \int_0^t \mu S_u\,du + \int_0^t \sigma S_u\,dW_u$, by Itô's formula (next item) applied to $(u, w) \mapsto S_0 \exp\bigl((\mu - \sigma^2/2) u + \sigma w\bigr)$ along $W$.
- [Itô's formula for Itô processes with locally integrable coefficients](../../../../Probability/stochastic-calculus/it-s-formula/ito-formula-for-ito-processes-time-dependent-loc.md): applied, for fixed $t < T$, to a function of class $C^{1,2}$ on $[0, \infty) \times \mathbb R$ that equals $f$ on $[0, t] \times [1/n, n]$, up to the exit time of $S$ from $[1/n, n]$, and then letting $n \to \infty$.

## Sources

- N. Privault, *Notes on Stochastic Finance*, version of 2 May 2026, Chapter 6, <https://personal.ntu.edu.sg/nprivault/MA5182/black-scholes-pde.pdf>: Proposition 6.1 with the Itô expansion (6.5), pp. 233–234, the bond holding of the delta hedge, p. 235, and the proof of Proposition 6.2, p. 235 (a solution of the Black–Scholes equation is the value of the self-financing strategy holding $\partial_x g(t, S_t)$ shares, (6.3)); the call price and its Delta, Propositions 6.3 and 6.4, pp. 237–240. Chapter 5, <https://personal.ntu.edu.sg/nprivault/MA5182/continuous-time-model.pdf>: the discounted stock price, Lemma 5.13, p. 214, and the self-financing condition as the discounted gains identity (5.18), Lemma 5.14, pp. 214–215. The hypothesis $r > 0$ is the source's (Section 5.4, (5.16), p. 213).
- N. Privault, *Introduction to Stochastic Finance with Market Examples*, 2nd edition, Chapman & Hall/CRC, 2022, the published edition of the notes above (not read; unverified)
- S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*, Springer, 2004, Section 4.5, for the delta hedge (not read; unverified)
