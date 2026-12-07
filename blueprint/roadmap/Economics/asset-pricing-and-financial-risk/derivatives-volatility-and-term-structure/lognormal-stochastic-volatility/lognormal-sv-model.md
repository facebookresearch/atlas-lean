# Lognormal stochastic volatility model

Let $(W, B)$ be a standard two-dimensional Brownian motion, $\rho \in [-1, 1]$, $Z_t = \rho W_t + \sqrt{1 - \rho^2}\,B_t$,
and let $\alpha > 0$, $\sigma_0 > 0$ and $F_0 > 0$. The *lognormal stochastic volatility model* is

$$
dF_t = \sigma_tF_t\,dW_t,\qquad d\sigma_t = \alpha\sigma_t\,dZ_t,
$$

with initial values $F_0$ and $\sigma_0$, made precise by the explicit processes

$$
\sigma_t = \sigma_0\exp\Bigl(\alpha Z_t - \frac{\alpha^2}{2}t\Bigr),\qquad
F_t = F_0\exp\Bigl(\int_0^t\sigma_s\,dW_s - \frac12\int_0^t\sigma_s^2\,ds\Bigr),\qquad t \ge 0 .
$$

With $\tau_n = \inf\{t \ge 0 : \sigma_t > n\}$, the continuity of $\sigma$ gives $\tau_n \to \infty$ almost surely.

## Depends on

- [Stochastic integral against a continuous local martingale](../../../../Probability/stochastic-calculus/it-integral/stochastic-integral-against-continuous-local-mar.md)
- [Existence of Brownian motion](../../../../Probability/stochastic-calculus/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Multidimensional Brownian motion](../../../../Probability/stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)

## Proof depends on

None. The only assertion, $\tau_n \to \infty$ almost surely, follows from the continuity of the paths of $\sigma$.

## Sources

- P.-L. Lions and M. Musiela, "Correlations and bounds for stochastic volatility models", *Annales de l'Institut Henri Poincaré C, Analyse non linéaire* 24(1):1–16, 2007, <https://doi.org/10.1016/j.anihpc.2005.05.007>, Section 1, equations (1) and (2), and Section 2.1, equations (3)–(6).
