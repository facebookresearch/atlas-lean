# The Black–Scholes call price tends to the call payoff at maturity

Let $K > 0$, $\sigma > 0$, $T > 0$ and $r > 0$, and for $0 \le t < T$ and $s > 0$ let $C(t, s)$ be the [Black–Scholes call price](../black-scholes-formula/black-scholes-call.md) with spot $s$, strike $K$, interest rate $r$, volatility $\sigma$ and time to maturity $T - t$:

$$C(t, s) = s\,\Phi(d_1) - K e^{-r(T-t)}\,\Phi(d_2),\qquad d_1 = \frac{\log(s/K) + (r + \sigma^2/2)(T-t)}{\sigma\sqrt{T-t}},\qquad d_2 = d_1 - \sigma\sqrt{T-t},$$

where $\Phi$ is the standard normal cumulative distribution function. Then for every $s > 0$,

$$\lim_{t \uparrow T} C(t, s) = (s - K)^+ = \max(s - K, 0).$$

In particular the limit is $0$ at the money, $s = K$.

## Depends on

- [Black–Scholes price of a European call](../black-scholes-formula/black-scholes-call.md)

## Proof depends on

None.

## Sources

- N. Privault, *Notes on Stochastic Finance*, version of 2 May 2026, <https://personal.ntu.edu.sg/nprivault/MA5182/black-scholes-pde.pdf>, Chapter 6, Exercise 6.4 a) ii), p. 265 (the terminal condition at $t = T$ of the call formula); the terminal condition of the call problem (6.11), p. 237. The hypothesis $r > 0$ is the source's (Section 5.4, (5.16), p. 213 of the chapter <https://personal.ntu.edu.sg/nprivault/MA5182/continuous-time-model.pdf>).
- N. Privault, *Introduction to Stochastic Finance with Market Examples*, 2nd edition, Chapman & Hall/CRC, 2022, the published edition of the notes above (not read; unverified)
