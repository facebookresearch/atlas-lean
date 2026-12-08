# Short-horizon control stationarity condition

This page concerns a policy maker who reduces contacts in a socially structured SIR model by optimizing over one short time step only. It asks which first-order condition a stationary contact reduction for that step satisfies.

**Model.** Individuals carry a social feature $a \in \Lambda$ (for example age). The densities $s(a,t)$, $i(a,t)$, $r(a,t)$, normalized so the population has total mass $1$, evolve by

$$\partial_t s = -s(a,t)\int_\Lambda \big(\beta(a, a_*) - u(a, a_*, t)\big)\, i(a_*, t)\, da_*, \qquad \partial_t i = -\partial_t s - \gamma(a) i, \qquad \partial_t r = \gamma(a) i,$$

with interaction kernel $\beta \ge 0$, recovery rate $\gamma(a) \ge 0$ and a contact-reduction control $u(a, a_*, t)$. Let $I(t) = \int_\Lambda i(a, t)\, da$ and let $\psi\colon [0, 1] \to \mathbb{R}_+$ be an increasing, differentiable "perception" function of the infected total (for example $\psi(I) = I^q/q$), with derivative $\psi'$. Let $\nu(a, a_*, t) > 0$ be the weight of the quadratic penalty on the control.

The explicit Euler step of the model over a step of length $h > 0$ is

$$s(a,t+h) = s(a,t) - h\, s(a,t)\int_\Lambda \big(\beta(a,a_*) - u(a,a_*,t)\big)\, i(a_*,t)\, da_*,$$

$$i(a,t+h) = i(a,t) + h\, s(a,t)\int_\Lambda \big(\beta(a,a_*) - u(a,a_*,t)\big)\, i(a_*,t)\, da_* - h\,\gamma(a)\, i(a,t),$$

and $I(t+h) = \int_\Lambda i(a, t+h)\, da$. On this step the control $u(\cdot, \cdot, t)$ is an unconstrained real function on $\Lambda^2$: the bounds $0 \le u \le \min\{M, \beta\}$ of the full control problem are not imposed, so the condition below describes a minimizer only when that minimizer lies strictly inside those bounds. A control is stationary for $J_h$ when the first variation of $J_h$ with respect to $u$ vanishes, and the stationarity condition is the equation this gives.

**Lemma.** On a step $[t, t+h]$, minimize $J_h(u) = \psi(I(t+h)) + \frac12\int_{\Lambda^2}\nu |u|^2\, da\, da_*$ subject to the explicit Euler step of the model. The stationarity condition is

$$\nu(a, a_*, t)\, u(a, a_*, t) = h\, s(a, t)\, i(a_*, t)\, \psi'(I(t+h)) \quad \text{for all } (a, a_*) \in \Lambda^2.$$

## Expansion

Since $I(t+h) = I(t) + h\int_\Lambda \big[s(a,t)\int_\Lambda(\beta - u)\, i(a_*,t)\, da_* - \gamma(a) i(a,t)\big] da$, the derivative of $I(t+h)$ with respect to $u(a, a_*)$ is $-h\, s(a,t)\, i(a_*,t)$, and setting the first variation of $J_h$ to zero gives the stationarity condition.

## Sources

- G. Albi, L. Pareschi, M. Zanella, "Control with uncertain data of socially structured compartmental epidemic models", *Journal of Mathematical Biology* 82 (2021) 63, section "Feedback controlled compartmental models", Eq. (12). <https://doi.org/10.1007/s00285-021-01617-y> (PMC8141280).
