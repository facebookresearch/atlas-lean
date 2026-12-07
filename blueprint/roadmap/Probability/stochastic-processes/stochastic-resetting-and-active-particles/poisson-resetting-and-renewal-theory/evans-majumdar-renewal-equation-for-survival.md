# Evans–Majumdar renewal equation for survival probability

Under Poisson resetting at rate $r > 0$, the survival probability $Q_r(x_0, t)$ against an absorbing target obeys a Volterra renewal equation whose Laplace transform reduces algebraically to the unreset survival Laplace transform evaluated at $r + s$.

Let $(X_t^{(r)})_{t \ge 0}$ be a stochastic process started at $x_0$ with Poisson resetting to $x_r$ at rate $r > 0$, and let $Q_0(y, t) = \mathbb{P}_y(T_0 > t)$ and $Q_r(y, t) = \mathbb{P}_y(T_r > t)$ be the survival probabilities up to time $t \ge 0$ against an absorbing target set $A$ ($x_0, x_r \notin A$). Assume $\mathbb{P}_{x_r}(T_0 < \infty) > 0$.

**First-renewal equation for survival.** For every $t \ge 0$,

$$
Q_r(x_0, t) = e^{-r t}\,Q_0(x_0, t) + r \int_0^t e^{-r \tau}\,Q_0(x_0, \tau)\,Q_r(x_r, t - \tau)\,d\tau.
$$

**Laplace-domain solution.** Let $\tilde{q}_0(y, s) = \int_0^{\infty} e^{-s t} Q_0(y, t)\,dt$ and $\tilde{q}_r(y, s) = \int_0^{\infty} e^{-s t} Q_r(y, t)\,dt$. For every $s \ge 0$, the identity

$$
r\,\tilde{q}_0(x_r, r + s) = \frac{r}{r + s}\Bigl(1 - \mathbb{E}_{x_r}\bigl[e^{-(r + s) T_0}\bigr]\Bigr) < 1
$$

holds whenever $\mathbb{P}_{x_r}(T_0 < \infty) > 0$, so the denominator $1 - r\,\tilde{q}_0(x_r, r + s)$ is strictly positive and

$$
\tilde{q}_r(x_0, s) = \frac{\tilde{q}_0(x_0, r + s)}{1 - r\,\tilde{q}_0(x_r, r + s)}.
$$

## Depends on

- [Stochastic process under Poisson resetting](poisson-stochastic-resetting-process.md)

## Proof depends on

- [Stochastic process under Poisson resetting](poisson-stochastic-resetting-process.md)
- [Evans–Majumdar renewal equations for the transition density](evans-majumdar-renewal-equations-for-propagator.md)

## Sources

- M. R. Evans and S. N. Majumdar, *Diffusion with stochastic resetting*, Phys. Rev. Lett. 106 (2011), 160601, [APS](https://doi.org/10.1103/PhysRevLett.106.160601).
- M. R. Evans, S. N. Majumdar, and G. Schehr, *Stochastic resetting and applications*, J. Phys. A: Math. Theor. 53 (2020), 193001, Section 3.1, [IOP](https://doi.org/10.1088/1751-8121/ab7cfe).
