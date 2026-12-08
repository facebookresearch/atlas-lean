# Endemic stability of SEIQRP system (26)

This page concerns the endemic equilibrium of the two-sided fractional SEIQRP model when $\alpha_1 > \alpha_2$, so that its recovery term is a fractional derivative. It asks when this equilibrium of the equivalent incommensurate system (26) is locally asymptotically stable.

**Fractional calculus.** For $0 < \alpha < 1$ the Caputo derivative is ${}^C D^\alpha_{0,t}f(t) = \frac{1}{\Gamma(1-\alpha)}\int_0^t (t-s)^{-\alpha}f'(s)\,ds$, with $\Gamma$ the Gamma function. For $\beta > 0$ the Riemann–Liouville integral is $I^{\beta}f(t) = \frac{1}{\Gamma(\beta)}\int_0^t (t-s)^{\beta-1}f(s)\,ds$. A fractional system is *commensurate* if all its orders are equal and *incommensurate* otherwise.

**Model.** The compartments are $S$ (susceptible), $E$ (exposed), $I$ (infectious), $Q$ (quarantined), $R$ (recovered) and $P$ (protected). All parameters are positive: $\Lambda$ inflow, $\beta_1,\beta_2$ transmission by exposed and infectious individuals, $\mu$ protection, $\rho$ natural death, $\gamma^{-1}$ latency, $\delta$ quarantine, $\theta$ recovery, $\eta$ disease death. The two-sided fractional model (the source's model (8)) takes rational orders $0 < \alpha_1, \alpha_2 < 1$ and puts the Caputo derivative ${}^C D^{\alpha_1}$ on every compartment. It replaces the recovery flow $\theta Q$ in the $Q$ and $R$ equations by $\theta D^{\alpha_1-\alpha_2}Q$, where $D^{\alpha_1-\alpha_2} = {}^C D^{\alpha_1} I^{\alpha_2}$ with $I^{\alpha_2}$ the Riemann–Liouville integral. This is a Caputo derivative of order $\alpha_1 - \alpha_2$ when $\alpha_1 > \alpha_2$:

$$\begin{aligned}
{}^C D^{\alpha_1} S &= \Lambda - \beta_1 SE - \beta_2 SI - (\mu+\rho)S, & {}^C D^{\alpha_1} E &= \beta_1 SE + \beta_2 SI - (\gamma+\rho)E, & {}^C D^{\alpha_1} I &= \gamma E - (\delta+\rho)I,\\
{}^C D^{\alpha_1} Q &= \delta I - \theta D^{\alpha_1-\alpha_2}Q - (\rho+\eta)Q, & {}^C D^{\alpha_1} R &= \theta D^{\alpha_1-\alpha_2}Q - \rho R, & {}^C D^{\alpha_1} P &= \mu S - \rho P.
\end{aligned}$$

Its basic reproduction number is

$$R_0 = \frac{\Lambda\big(\beta_1(\delta+\rho) + \beta_2\gamma\big)}{(\gamma+\rho)(\delta+\rho)(\mu+\rho)} .$$

**Equivalent system (26).** The incommensurate cases are those with $\alpha_1 \ne \alpha_2$, and this page takes $\alpha_1 > \alpha_2$. Then the variables $\tilde Q = {}^C D^{\alpha_2}Q + \theta Q$ and $\tilde R = {}^C D^{\alpha_2}R - \theta Q$ give the equivalent system (the source's system (26)) with orders $\alpha_1 - \alpha_2$, $\alpha_2$ and $\alpha_1$. It keeps the $S$, $E$, $I$ and $P$ equations of model (8) and replaces the $Q$ and $R$ equations by

$${}^C D^{\alpha_2} Q = \tilde Q - \theta Q, \qquad {}^C D^{\alpha_1-\alpha_2}\tilde Q = \delta I - (\rho+\eta)Q, \qquad {}^C D^{\alpha_2} R = \tilde R + \theta Q, \qquad {}^C D^{\alpha_1-\alpha_2}\tilde R = -\rho R.$$

An equilibrium of system (26) is a constant state at which all its right-hand sides vanish, and it is endemic when $E$ and $I$ are positive. For $R_0 > 1$ the endemic equilibrium $P_E$ has $S = S^* = \frac{(\gamma+\rho)(\delta+\rho)}{\beta_1(\delta+\rho)+\beta_2\gamma}$, $E = E^* = \frac{\Lambda-(\mu+\rho)S^*}{\gamma+\rho}$, $I = I^* = \frac{\gamma E^*}{\delta+\rho}$, $Q = Q^* = \delta I^*/(\rho+\eta)$, $\tilde Q = \theta Q^*$, $R = 0$, $\tilde R = -\theta Q^*$ and $P = \mu S^*/\rho$.

**Characteristic equation.** Write $\alpha_1 = n_1/d_1$ and $\alpha_2 = n_2/d_2$ in lowest terms, with $n_j$ and $d_j$ positive integers with no common factor. Let $M$ be the least common multiple of the denominators $d_1$ and $d_2$, so that $M\alpha_1$, $M\alpha_2$ and $M(\alpha_1-\alpha_2)$ are positive integers. Order the variables as $(S,E,I,Q,\tilde Q,R,\tilde R,P)$ and let $J$ be the Jacobian matrix of the right-hand sides of system (26) at $P_E$. The characteristic equation in the complex variable $\lambda$ is

$$\det\big(\operatorname{diag}(\lambda^{M\alpha_1},\lambda^{M\alpha_1},\lambda^{M\alpha_1},\lambda^{M\alpha_2},\lambda^{M(\alpha_1-\alpha_2)},\lambda^{M\alpha_2},\lambda^{M(\alpha_1-\alpha_2)},\lambda^{M\alpha_1}) - J\big) = 0 .$$

$J$ is block triangular with diagonal blocks for $(S,E,I)$, $(Q,\tilde Q)$, $(R,\tilde R)$ and $P$, so the left side is the product of the corresponding factors

$$\det\big(\lambda^{M\alpha_1}\mathrm{Id} - J_{SEI}\big), \qquad \lambda^{M\alpha_1} + \theta\lambda^{M(\alpha_1-\alpha_2)} + \rho + \eta, \qquad (\lambda^{M\alpha_1}+\rho)^2,$$

where $\mathrm{Id}$ is the $3\times 3$ identity matrix and

$$J_{SEI} = \begin{pmatrix} -\beta_1E^*-\beta_2I^*-(\mu+\rho) & -\beta_1S^* & -\beta_2S^*\\ \beta_1E^*+\beta_2I^* & \beta_1S^*-(\gamma+\rho) & \beta_2S^*\\ 0 & \gamma & -(\delta+\rho)\end{pmatrix}.$$

Here $\arg\lambda \in (-\pi,\pi]$ is the principal argument of a nonzero complex number $\lambda$, and stability of an equilibrium means local asymptotic stability.

**Theorem.** Here the incommensurate cases are restricted to $\alpha_1 > \alpha_2$ with $R_0 > 1$, and the only equilibrium considered is the endemic equilibrium $P_E$ of system (26). Then in the incommensurate cases stability of each equilibrium holds whenever the roots of the corresponding factors of the characteristic equation satisfy $|\arg\lambda| > \pi/(2M)$.

## Depends on

- [Basic reproduction number from the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Existence of the SEIQRP endemic equilibrium](existence-of-the-seiqrp-endemic-equilibrium.md)

## Proof depends on

- [Incommensurate linear stability criterion](incommensurate-linear-stability-criterion.md)

## Sources

- W. Ma, Y. Zhao, L. Guo, Y. Chen, "Qualitative and quantitative analysis of the COVID-19 pandemic by a two-side fractional-order compartmental model", ISA Transactions (2022), Section 4.1.3, Theorem 6, <https://doi.org/10.1016/j.isatra.2022.01.008>, PMCID PMC8753533.
