# The lognormal stochastic volatility forward price is a supermartingale

In the [lognormal stochastic volatility model](lognormal-sv-model.md), for every correlation $\rho \in [-1, 1]$, the
forward price $(F_t)_{t \ge 0}$ is a continuous, positive, integrable supermartingale with respect to the filtration of
$(W, B)$; in particular $E[F_t] \le F_0$ for all $t \ge 0$.

## Depends on

- [Lognormal stochastic volatility model](lognormal-sv-model.md)

## Proof depends on

- [Exponential martingale for bounded integrands](../../../../Probability/stochastic-calculus/it-s-formula/exponential-martingale-for-bounded-integrands.md)
- [Localized Itô integral and integrals up to stopping times](../../../../Probability/stochastic-calculus/it-integral/localized-ito-integral-and-integrals-up-to-stopp.md)
- [Local martingales and localization](../../../../Probability/martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)

For each integer $n \ge \sigma_0$, the continuity of $\sigma$ gives $\sigma_s \le n$ for all $s \le \tau_n$, so $\theta = \sigma\mathbf 1_{[0,\tau_n]}$ is progressive and bounded by $n$. The stopping identity of the localized Itô integral gives $\int_0^{t\wedge\tau_n}\sigma_s\,dW_s = \int_0^t\theta_s\,dW_s$, and $\int_0^{t\wedge\tau_n}\sigma_s^2\,ds = \int_0^t\theta_s^2\,ds$, so $F_{t\wedge\tau_n}$ $= F_0\exp(\int_0^t\theta_s\,dW_s - \frac12\int_0^t\theta_s^2\,ds)$, a martingale by the first page. As $\tau_n \to \infty$, $F$ is a nonnegative local martingale, hence a supermartingale by the third page.

## Sources

- P.-L. Lions and M. Musiela, "Correlations and bounds for stochastic volatility models", *Annales de l'Institut Henri Poincaré C, Analyse non linéaire* 24(1):1–16, 2007, <https://doi.org/10.1016/j.anihpc.2005.05.007>, Proposition 2.1 and its proof (Fatou's lemma applied to the martingales $F_{t\wedge\tau_n}$, and the supermartingales $F_{t\wedge\tau_n} \wedge M$).
