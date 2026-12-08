# Feedback limit of short-horizon epidemic control

This page concerns the short-horizon contact-reduction strategy in a socially structured SIR model when the step length tends to zero. It asks which closed-loop model, using only current information, this limit produces.

**Model.** Individuals carry a social feature $a \in \Lambda$ (for example age). The densities $s(a,t)$, $i(a,t)$, $r(a,t)$, normalized so the population has total mass $1$, evolve by

$$\partial_t s = -s(a,t)\int_\Lambda \big(\beta(a, a_*) - u(a, a_*, t)\big)\, i(a_*, t)\, da_*, \qquad \partial_t i = -\partial_t s - \gamma(a) i, \qquad \partial_t r = \gamma(a) i,$$

with interaction kernel $\beta \ge 0$, recovery rate $\gamma(a) \ge 0$ and a contact-reduction control $u(a, a_*, t)$. Let $I(t) = \int_\Lambda i(a, t)\, da$ and let $\psi\colon [0, 1] \to \mathbb{R}_+$ be an increasing "perception" function of the infected total (for example $\psi(I) = I^q/q$), differentiable with continuous derivative $\psi'$.

On a step $[t, t+h]$ of length $h > 0$, the short-horizon control minimizes $J_h(u) = \psi(I(t+h)) + \frac12\int_{\Lambda^2}\nu |u|^2\, da\, da_*$, with penalty weight $\nu(a, a_*, t) > 0$, subject to the explicit Euler step of the model. Its stationarity condition is $\nu(a, a_*, t)\, u(a, a_*, t) = h\, s(a, t)\, i(a_*, t)\, \psi'(I(t+h))$ ([Short-horizon control stationarity condition](short-horizon-control-stationarity-condition.md)). Let $\kappa(a, a_*, t) > 0$ be a rescaled penalty weight.

**Proposition.** Scaling the penalty as $\nu = h\kappa$ and letting $h \to 0$ gives the feedback-controlled model with effective kernel

$$\beta(a, a_*) - \frac{s(a, t)\, i(a_*, t)\, \psi'(I(t))}{\kappa(a, a_*, t)},$$

that is, the model above with $\beta(a, a_*) - u(a, a_*, t)$ replaced by this kernel:

$$\partial_t s = -s(a,t)\int_\Lambda \Big(\beta(a, a_*) - \frac{s(a, t)\, i(a_*, t)\, \psi'(I(t))}{\kappa(a, a_*, t)}\Big)\, i(a_*, t)\, da_*, \qquad \partial_t i = -\partial_t s - \gamma(a) i, \qquad \partial_t r = \gamma(a) i.$$

## Expansion

Substituting $u = s\, i\, \psi'/\kappa$ into the dynamics gives the feedback-controlled model. This is suboptimal for the full horizon problem, whose optimality system couples the state to a backward adjoint system, but it needs only current information.

## Sources

- G. Albi, L. Pareschi, M. Zanella, "Control with uncertain data of socially structured compartmental epidemic models", *Journal of Mathematical Biology* 82 (2021) 63, section "Feedback controlled compartmental models", Eqs. (13a)–(13c). <https://doi.org/10.1007/s00285-021-01617-y> (PMC8141280).
