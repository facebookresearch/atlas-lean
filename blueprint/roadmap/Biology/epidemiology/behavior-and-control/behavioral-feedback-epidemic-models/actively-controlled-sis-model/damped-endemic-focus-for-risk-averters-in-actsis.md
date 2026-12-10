# Damped endemic focus for risk-averters in actSIS

This page describes the equilibria, their stability, the kind of bifurcation and the shape of the transient approach to the endemic state in the actively controlled SIS (actSIS) model when every individual is a risk-averter. It also compares the endemic level with that of the uncontrolled SIS model.

**Model.** In the actively controlled SIS (actSIS) model, the infected fraction $p\in[0,1]$ evolves with an infection rate $\bar\beta\alpha(p_s)$. Here $\bar\beta$ is the intrinsic transmission rate, $\delta > 0$ is the rate at which infected individuals recover, and $\alpha(p_s)\in[0,1]$ is an effective contact rate. Individuals adjust it using a delayed, low-pass-filtered observation $p_s$ of the infection level, with time constant $\tau_s > 0$:

$$\dot p = \bar\beta\,\alpha(p_s)(1-p)p - \delta p,\qquad \tau_s\dot p_s = -p_s + p .$$

Let $\phi(p;\mu,\nu) = \big(1 + (p(1-\mu)/(\mu(1-p)))^{-\nu}\big)^{-1}$ be an increasing sigmoid on $[0,1]$ with location parameter $\mu\in(0,1)$, so that $\phi(\mu) = 1/2$, and slope parameter $\nu$. **Risk-averters** use $\alpha = 1 - \phi^A$ with $\phi^A := \phi(\cdot;\mu_A,\nu_A)$: they reduce contacts as prevalence rises. Write $\phi^{A\prime}$ for the derivative of $\phi^A$.

An equilibrium is a state $(p,p_s)$ at which both right-hand sides vanish. The infection-free equilibrium is $p = p_s = 0$. The endemic equilibrium is $p = p_s = p^*$ with $p^*\in(0,1)$. Stable means locally asymptotically stable. A stable focus is an equilibrium whose linearization has a pair of complex-conjugate eigenvalues with negative real part, so nearby solutions spiral into it. A transcritical bifurcation at $\bar\beta = \delta$ means that the endemic branch meets the infection-free branch there and the two exchange stability. The uncontrolled SIS model is the case $\alpha \equiv 1$, that is $\dot p = \bar\beta(1-p)p - \delta p$. For $\bar\beta > \delta$ its endemic level is $1 - \delta/\bar\beta$.

**Theorem.** (risk-averters) With $\alpha = 1 - \phi^A$:

1. The infection-free equilibrium is stable if $\bar\beta < \delta$. The endemic equilibrium, solving $(1-\phi^A(p^*))(1-p^*) = \delta/\bar\beta$, exists exactly when $\bar\beta > \delta$ and is then always stable, so the bifurcation is transcritical as in the SIS model.
2. Let $a = \delta p^*/(1-p^*)$, $b = \frac{1-p^*}{1-\phi^A(p^*)}\phi^{A\prime}(p^*)$ and $c = 1/\tau_s$. The endemic equilibrium is a stable focus, with oscillatory overshoot, if $b > (a-c)^2/(4ac)$.
3. The endemic level satisfies $p^* < 1 - \delta/\bar\beta$, the SIS endemic level.

## Expansion

Equilibria satisfy $p = p_s$ and $\bar\beta\alpha(p)(1-p) = \delta$. At an endemic state the Jacobian of the planar system has trace $-a-c$ and determinant $c\,\frac{p^*}{1-p^*}\big(\delta - \bar\beta\alpha'(p^*)(1-p^*)^2\big)$, which for risk-averters equals $ac(1+b)$. For averters, $\alpha' < 0$ makes the determinant positive whenever the endemic state exists. The discriminant condition $(a+c)^2 < 4ac(1+b)$ gives complex eigenvalues, which is exactly $b > (a-c)^2/(4ac)$.

## Depends on

None.

## Proof depends on

- [Routh–Hurwitz: a real 2 × 2 matrix is Hurwitz iff tr M < 0 < det M](../../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-hurwitz-iff-trace-neg-and-det-pos.md)
- [Lyapunov's indirect method (linearized stability), conditional decay form](../../../../../Analysis/ordinary-differential-equations/lyapunov-s-indirect-method/global-solution-decay-of-has-fderiv-at.md)

## Sources

- Y. Zhou, S. A. Levin and N. E. Leonard, "Active Control and Sustained Oscillations in actSIS Epidemic Dynamics", arXiv:2007.01424 (2020), Section 3, Theorem 3.2, <https://doi.org/10.48550/arXiv.2007.01424>.
