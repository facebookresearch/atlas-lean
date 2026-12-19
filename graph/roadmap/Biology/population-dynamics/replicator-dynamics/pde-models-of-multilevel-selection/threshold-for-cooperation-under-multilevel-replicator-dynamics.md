# Threshold for cooperation under multilevel replicator dynamics

**Model.** Groups contain cooperators (fraction $x$) and defectors; individuals reproduce at rates $\pi_C(x), \pi_D(x)$ and groups at rate $G(x)$, all continuously differentiable on $[0,1]$, with an individual advantage to defect $\pi_D(x) > \pi_C(x)$ for $x \in [0,1]$ and a collective advantage $G(1) > G(0)$. Group compositions evolve by the multilevel equation, written for densities as

$$\partial_t f(t, x) = -\partial_x\big[x(1-x)\big(\pi_C(x) - \pi_D(x)\big) f(t, x)\big] + \lambda\, f(t, x)\Big[G(x) - \int_0^1 G(y) f(t, y)\, dy\Big],$$

where $\lambda > 0$ is the relative strength of among-group to within-group selection; the equation is taken in the following weak sense. The initial law $\mu_0 = f_0\,dx$ is absolutely continuous, and the solution is a family of probability measures $\mu_t$ on $[0,1]$, $t \ge 0$, with $\mu_0$ at $t = 0$, that solves the equation weakly against $C^1$ test functions: for every continuously differentiable $\varphi$ and every $t \ge 0$,

$$\frac{d}{dt}\int \varphi\, d\mu_t = \int \Big[x(1-x)\big(\pi_C(x) - \pi_D(x)\big)\varphi'(x) + \lambda\Big(G(x) - \int G\, d\mu_t\Big)\varphi(x)\Big]\, d\mu_t(x),$$

the derivative in $t$ being taken within $[0, \infty)$, so from the right at $t = 0$. Convergence of $\mu_t$ to a measure $\nu$ as $t \to \infty$ means weak convergence: $\int g\, d\mu_t \to \int g\, d\nu$ for every bounded continuous $g$.

**Hölder exponent.** The initial law $\mu_0$ has Hölder exponent $\theta = \inf\{\Theta \ge 0 : \mu_0([1-y, 1]) \,/\, y^{\Theta}$ tends to a finite positive limit as $y \to 0^+\}$ at $x = 1$, and $\theta > 0$.

**Theorem.** Let

$$\lambda^* = \frac{\theta\,\big(\pi_D(1) - \pi_C(1)\big)}{G(1) - G(0)} .$$

If $\lambda \le \lambda^*$, $\mu_t$ converges weakly to $\delta_0$ (all groups become pure defectors). If $\lambda > \lambda^*$, $\mu_t$ converges weakly to a probability measure $\nu$ on $[0,1]$ that is absolutely continuous, solves the stationary weak equation

$$\int \Big[x(1-x)\big(\pi_C(x) - \pi_D(x)\big)\varphi'(x) + \lambda\Big(G(x) - \int G\, d\nu\Big)\varphi(x)\Big]\, d\nu(x) = 0 \quad \text{for every } C^1 \text{ function } \varphi,$$

and has $\int x\, d\nu > 0$; moreover $\int G\, d\mu_t \to G(1) - (\theta/\lambda)\big(\pi_D(1) - \pi_C(1)\big)$, and

$$\langle G\rangle_\nu = \int G\, d\nu = G(1) - \frac{\theta}{\lambda}\big(\pi_D(1) - \pi_C(1)\big) = \frac{\lambda^*}{\lambda} G(0) + \Big(1 - \frac{\lambda^*}{\lambda}\Big) G(1).$$

**Shadow of lower-level selection.** In the second case, $\langle G\rangle_\nu \le G(1)$; and $G(1) - (\theta/\lambda)\big(\pi_D(1) - \pi_C(1)\big) \to G(1)$ as $\lambda \to \infty$.

## Sources

- D. B. Cooney, S. A. Levin, Y. Mori, J. B. Plotkin, "Evolutionary dynamics within and among competing groups", Proceedings of the National Academy of Sciences USA 120 (2023) e2216186120, equations [2]–[12] and [14] (PDE [5], characteristic representation [6]–[7], Hölder exponent [8], threshold [9], steady-state payoff [10]–[12]), with Proposition 2.1 of the SI Appendix, <https://doi.org/10.1073/pnas.2216186120>.
