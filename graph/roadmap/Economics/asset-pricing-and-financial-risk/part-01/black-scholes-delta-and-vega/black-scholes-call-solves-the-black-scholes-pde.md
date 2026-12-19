# The Black–Scholes call price solves the Black–Scholes PDE

Let $K > 0$, $\sigma > 0$, $T > 0$ and $r > 0$. For $0 \le t < T$ and $s > 0$ let $C(t, s)$ be the [Black–Scholes call price](../black-scholes-formula/black-scholes-call.md) with spot $s$, strike $K$, interest rate $r$, volatility $\sigma$ and time to maturity $T - t$:

$$C(t, s) = s\,\Phi(d_1) - K e^{-r(T-t)}\,\Phi(d_2),\qquad d_1 = \frac{\log(s/K) + (r + \sigma^2/2)(T-t)}{\sigma\sqrt{T-t}},\qquad d_2 = d_1 - \sigma\sqrt{T-t},$$

where $\Phi$ is the standard normal cumulative distribution function. Then $C$ is continuously differentiable once in $t$ and twice in $s$ on $[0, T) \times (0, \infty)$ (one-sided in $t$ at $t = 0$), and it satisfies the Black–Scholes partial differential equation

$$\frac{\partial C}{\partial t}(t, s) + r s\,\frac{\partial C}{\partial s}(t, s) + \frac12\sigma^2 s^2\,\frac{\partial^2 C}{\partial s^2}(t, s) = r\,C(t, s),\qquad 0 \le t < T,\ s > 0.$$

The time to maturity $T - t$ is positive throughout, so none of the conventions of the linked formula page for $\sigma = 0$ or a nonpositive maturity enter.

## Depends on

- [Black–Scholes price of a European call](../black-scholes-formula/black-scholes-call.md)
- [Partial derivative along a coordinate axis](../../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

- [The spot derivative of the Black–Scholes call price is Φ(d₁)](has-deriv-at-black-scholes-call-s0.md): with maturity $T - t$, $\partial_s C(t, s) = \Phi(d_1)$, and differentiating once more gives $\partial_s^2 C(t, s) = \varphi(d_1) / (s\sigma\sqrt{T-t})$, where $\varphi$ is the standard normal density.
- [Black–Scholes density identity S0 φ(d₁) = K e⁻ʳᵀ φ(d₂)](black-scholes-phi-identity.md): with maturity $T - t$, it reduces the time derivative to $\partial_t C(t, s) = -\sigma s\,\varphi(d_1) / (2\sqrt{T-t}) - rK e^{-r(T-t)}\Phi(d_2)$; substituting the three derivatives gives the equation.

## Sources

- N. Privault, *Notes on Stochastic Finance*, version of 2 May 2026, <https://personal.ntu.edu.sg/nprivault/MA5182/black-scholes-pde.pdf>, Chapter 6: the call problem (6.11) and Proposition 6.3, pp. 237–238, with the formula (6.12)–(6.14) on $0 \le t < T$; its proof, Proposition 6.11, pp. 261–262; the Delta (6.17), Proposition 6.4, p. 240. The hypothesis $r > 0$ is the source's (Section 5.4, (5.16), p. 213 of the chapter <https://personal.ntu.edu.sg/nprivault/MA5182/continuous-time-model.pdf>).
- N. Privault, *Introduction to Stochastic Finance with Market Examples*, 2nd edition, Chapman & Hall/CRC, 2022, the published edition of the notes above (not read; unverified)
- F. Black and M. Scholes, "The pricing of options and corporate liabilities", *Journal of Political Economy* 81(3):637–654, 1973, for the equation and its call solution (not read; unverified)
- S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*, Springer, 2004, Section 4.5, for the Black–Scholes–Merton equation (not read; unverified)
