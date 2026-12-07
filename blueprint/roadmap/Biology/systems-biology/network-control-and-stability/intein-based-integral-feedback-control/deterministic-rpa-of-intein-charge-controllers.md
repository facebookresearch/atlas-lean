# Deterministic RPA of intein-charge controllers

This page concerns intein-based integral controllers: a controller network whose species carry split-intein segments, in feedback with an arbitrary regulated network. In the deterministic (ODE) setting, it asks where the regulated output settles when the closed loop is stable, and which controller quantity acts as the integrator.

**Setting.** A regulated network with species $X_1,\dots,X_L$ is in feedback with a controller network with species $Z_1,\dots,Z_M$. The controller acts only on the input species $X_1$ and senses only the regulated output $X_L$. Lowercase letters denote concentrations, which evolve by ordinary differential equations. So $x_L(t)$ is the concentration of $X_L$ at time $t$, and $z = (z_1,\dots,z_M)^\top$ is the vector of controller concentrations, where $z_i$ is the concentration of $Z_i$. Each controller species $Z_i$ contains $q_i^+$ active C-terminal and $q_i^-$ active N-terminal split-intein segments; set $q = (q_1^+ - q_1^-,\dots,q_M^+ - q_M^-)^\top$. The setpoint and sensing reactions are

$$\varnothing \xrightarrow{\ \mu_i + \theta_i x_L\ } Z_i\qquad (i = 1,\dots,M),$$

with $\mu = (\mu_i) \ge 0$, $\theta = (\theta_i) \ge 0$, such that $q^\top\mu$ and $q^\top\theta$ are nonzero and of opposite signs (for example $q^\top\mu > 0 > q^\top\theta$, as in the antithetic case). All other controller reactions (splicing of complementary intein halves, binding, conversion, actuation of $X_1$) conserve the net charge $q^\top z$. There is no dilution of controller species.

**Theorem.** If the closed loop is stable (converges to a steady state), then

$$\lim_{t\to\infty} x_L(t) = -\frac{q^\top\mu}{q^\top\theta} > 0,$$

for every value of the regulated network's parameters and every constant disturbance. The integrated variable $z_I = q^\top z$ satisfies

$$z_I(t) = z_I(0) + \int_0^t \big(\mu_{\mathrm{eff}} - \theta_{\mathrm{eff}}\,x_L(\tau)\big)\,d\tau,\qquad \mu_{\mathrm{eff}} = q^\top\mu,\ \ \theta_{\mathrm{eff}} = -q^\top\theta.$$

## Expansion

Because every reaction other than setpoint and sensing leaves $q^\top z$ unchanged, $\frac{d}{dt}q^\top z = q^\top\mu + (q^\top\theta)\,x_L$. At a steady state the left side is zero, which fixes $x_L$ independently of everything downstream. This is the integral-feedback mechanism behind [perfect adaptation](../../integral-feedback-and-perfect-adaptation/has-perfect-adaptation.md). The antithetic integral motif is the special case $\mu_1, \theta_2 > 0$, all other $\mu_i, \theta_j = 0$, and $q = (1,-1,\dots)^\top$, which gives the setpoint $\mu_1/\theta_2$. Without the sign condition the setpoint formula breaks down. If setpoint and sensing act only on an intein-free species, $q^\top\mu = q^\top\theta = 0$ and there is no integral action (the source's proof divides by $q^\top\theta$ without assuming it nonzero). With dilution of controller species the adaptation is no longer exact, but it remains close when dilution is slow compared with the controller reactions.

## Depends on

- [Perfect adaptation](../../integral-feedback-and-perfect-adaptation/has-perfect-adaptation.md)

## Proof depends on

None.

## Sources

- Anastassov S, Filo M, Chang CH, Khammash M, "A cybergenetic framework for engineering intein-mediated integral feedback control systems", Nat Commun (2023), Theorem 1, Eqs. (2)–(3), <https://doi.org/10.1038/s41467-023-36863-9>, PMCID PMC10008564.
