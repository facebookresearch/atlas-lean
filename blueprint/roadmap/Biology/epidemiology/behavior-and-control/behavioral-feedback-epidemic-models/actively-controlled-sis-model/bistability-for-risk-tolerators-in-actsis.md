# Bistability for risk-tolerators in actSIS

This page describes the equilibria, their stability and the bifurcation in the transmission rate of the actively controlled SIS (actSIS) model when every individual is a risk-tolerator. It also compares the epidemic threshold of this model with that of the uncontrolled SIS model.

**Model.** In the actively controlled SIS (actSIS) model, the infected fraction $p\in[0,1]$ evolves with an infection rate $\bar\beta\alpha(p_s)$. Here $\bar\beta$ is the intrinsic transmission rate, $\delta > 0$ is the rate at which infected individuals recover, and $\alpha(p_s)\in[0,1]$ is an effective contact rate. Individuals adjust it using a delayed, low-pass-filtered observation $p_s$ of the infection level, with time constant $\tau_s > 0$:

$$\dot p = \bar\beta\,\alpha(p_s)(1-p)p - \delta p,\qquad \tau_s\dot p_s = -p_s + p .$$

Let $\phi(p;\mu,\nu) = \big(1 + (p(1-\mu)/(\mu(1-p)))^{-\nu}\big)^{-1}$ be an increasing sigmoid on $[0,1]$ with location parameter $\mu\in(0,1)$, so that $\phi(\mu) = 1/2$, and slope parameter $\nu$. **Risk-tolerators** use $\alpha = \phi^T := \phi(\cdot;\mu_T,\nu_T)$: they make more contacts as prevalence rises. Write $\phi^{T\prime}$ for the derivative of $\phi^T$.

An equilibrium is a state $(p,p_s)$ at which both right-hand sides vanish. The infection-free equilibrium is $p = p_s = 0$. An endemic equilibrium is $p = p_s = p^*$ with $p^*\in(0,1)$. Stable means locally asymptotically stable. The uncontrolled SIS model is the case $\alpha \equiv 1$, that is $\dot p = \bar\beta(1-p)p - \delta p$, and its epidemic threshold is $\bar\beta/\delta = 1$. The critical transmission rate is $\bar\beta_c = \delta/\max_{p\in[0,1]}\phi^T(p)(1-p)$, the value of $\bar\beta$ at which endemic equilibria first appear. The epidemic threshold of the actSIS model is $\bar\beta_c/\delta$.

**Theorem.** (risk-tolerators) With $\alpha = \phi^T$:

1. The infection-free equilibrium $p = p_s = 0$ is always stable.
2. Endemic equilibria $p = p_s = p^*$ solve $\phi^T(p^*)(1-p^*) = \delta/\bar\beta$. There are zero, one or two of them, and such an equilibrium is stable if $\phi^{T\prime}(p^*)(1-p^*)^2 < \delta/\bar\beta$.
3. A saddle-node bifurcation at $(\bar\beta_c, p^*)$ creates a stable upper branch and an unstable lower branch, with $\bar\beta_c/\delta > 1$. The epidemic threshold is therefore larger than that of the uncontrolled SIS model.
4. For $\bar\beta > \bar\beta_c$ the infection-free and endemic states are bistable. For $\bar\beta \le \bar\beta_c$ the infection-free state is the only stable equilibrium.

## Expansion

Equilibria satisfy $p = p_s$ and $\bar\beta\alpha(p)(1-p) = \delta$. At an endemic state the Jacobian of the planar system has trace $-\delta p^*/(1-p^*) - 1/\tau_s$ and determinant $\frac{1}{\tau_s}\,\frac{p^*}{1-p^*}\big(\delta - \bar\beta\alpha'(p^*)(1-p^*)^2\big)$. For tolerators, $\alpha(0) = 0$ makes $p = 0$ stable regardless of $\bar\beta$. The hump-shaped curve $\phi^T(p)(1-p)$ produces the fold.

## Depends on

None.

## Proof depends on

- [Routh–Hurwitz: a real 2 × 2 matrix is Hurwitz iff tr M < 0 < det M](../../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-hurwitz-iff-trace-neg-and-det-pos.md)
- [Lyapunov's indirect method (linearized stability), conditional decay form](../../../../../Analysis/ordinary-differential-equations/lyapunov-s-indirect-method/global-solution-decay-of-has-fderiv-at.md)
- [Lyapunov's indirect method, instability](../../../../../Analysis/ordinary-differential-equations/lyapunov-s-indirect-method/exists-unstable-of-has-fderiv-at.md)

## Sources

- Y. Zhou, S. A. Levin and N. E. Leonard, "Active Control and Sustained Oscillations in actSIS Epidemic Dynamics", arXiv:2007.01424 (2020), Section 3, Theorem 3.1, <https://doi.org/10.48550/arXiv.2007.01424>.
