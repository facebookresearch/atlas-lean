# Existence of the SEIQRP endemic equilibrium

This page asks for which parameter values the two-sided fractional SEIQRP model has an endemic equilibrium. This is a steady state in which the infection persists, and the answer is given in terms of the basic reproduction number $R_0$.

**Fractional calculus.** For $0 < \alpha < 1$ the Caputo derivative is ${}^C D^\alpha_{0,t}f(t) = \frac{1}{\Gamma(1-\alpha)}\int_0^t (t-s)^{-\alpha}f'(s)\,ds$, with $\Gamma$ the Gamma function. For $\beta > 0$ the Riemann–Liouville integral is $I^{\beta}f(t) = \frac{1}{\Gamma(\beta)}\int_0^t (t-s)^{\beta-1}f(s)\,ds$.

**Model.** The compartments are $S$ (susceptible), $E$ (exposed), $I$ (infectious), $Q$ (quarantined), $R$ (recovered) and $P$ (protected). All parameters are positive: $\Lambda$ inflow, $\beta_1,\beta_2$ transmission by exposed and infectious individuals, $\mu$ protection, $\rho$ natural death, $\gamma^{-1}$ latency, $\delta$ quarantine, $\theta$ recovery, $\eta$ disease death. The two-sided fractional model (the source's model (8)) takes rational orders $0 < \alpha_1, \alpha_2 < 1$ and puts the Caputo derivative ${}^C D^{\alpha_1}$ on every compartment. It replaces the recovery flow $\theta Q$ in the $Q$ and $R$ equations by $\theta D^{\alpha_1-\alpha_2}Q$, where $D^{\alpha_1-\alpha_2} = {}^C D^{\alpha_1} I^{\alpha_2}$ with $I^{\alpha_2}$ the Riemann–Liouville integral. This is a fractional integral of order $\alpha_2 - \alpha_1$ when $\alpha_1 < \alpha_2$, and a Caputo derivative of order $\alpha_1 - \alpha_2$ when $\alpha_1 > \alpha_2$:

$$\begin{aligned}
{}^C D^{\alpha_1} S &= \Lambda - \beta_1 SE - \beta_2 SI - (\mu+\rho)S, & {}^C D^{\alpha_1} E &= \beta_1 SE + \beta_2 SI - (\gamma+\rho)E, & {}^C D^{\alpha_1} I &= \gamma E - (\delta+\rho)I,\\
{}^C D^{\alpha_1} Q &= \delta I - \theta D^{\alpha_1-\alpha_2}Q - (\rho+\eta)Q, & {}^C D^{\alpha_1} R &= \theta D^{\alpha_1-\alpha_2}Q - \rho R, & {}^C D^{\alpha_1} P &= \mu S - \rho P.
\end{aligned}$$

Its basic reproduction number is

$$R_0 = \frac{\Lambda\big(\beta_1(\delta+\rho) + \beta_2\gamma\big)}{(\gamma+\rho)(\delta+\rho)(\mu+\rho)} .$$

**The three cases.** The commensurate case is $\alpha_1 = \alpha_2$. Then the recovery term $\theta D^{\alpha_1-\alpha_2}Q$ is the flow $\theta Q$, so the $Q$ and $R$ equations are ${}^C D^{\alpha_1} Q = \delta I - (\theta+\rho+\eta)Q$ and ${}^C D^{\alpha_1} R = \theta Q - \rho R$. For $\alpha_1 < \alpha_2$, the variable $\tilde Q = I^{\alpha_2-\alpha_1}Q$ (so ${}^C D^{\alpha_2-\alpha_1}\tilde Q = Q$) gives the equivalent incommensurate system (the source's system (12)) with orders $\alpha_2 - \alpha_1$ and $\alpha_1$. It keeps the $S$, $E$, $I$ and $P$ equations above and replaces the $Q$ and $R$ equations by

$${}^C D^{\alpha_1} Q = \delta I - \theta\tilde Q - (\rho+\eta)Q, \qquad {}^C D^{\alpha_2-\alpha_1}\tilde Q = Q, \qquad {}^C D^{\alpha_1} R = \theta\tilde Q - \rho R.$$

For $\alpha_1 > \alpha_2$, the variables $\tilde Q = {}^C D^{\alpha_2}Q + \theta Q$ and $\tilde R = {}^C D^{\alpha_2}R - \theta Q$ give the equivalent system (26) with orders $\alpha_1 - \alpha_2$, $\alpha_2$ and $\alpha_1$. It keeps the $S$, $E$, $I$ and $P$ equations above and replaces the $Q$ and $R$ equations by

$${}^C D^{\alpha_2} Q = \tilde Q - \theta Q, \qquad {}^C D^{\alpha_1-\alpha_2}\tilde Q = \delta I - (\rho+\eta)Q, \qquad {}^C D^{\alpha_2} R = \tilde R + \theta Q, \qquad {}^C D^{\alpha_1-\alpha_2}\tilde R = -\rho R.$$

**Equilibria.** An equilibrium is a constant state at which all right-hand sides of the case's system vanish. It is disease-free when $E = I = 0$, and it is endemic when $E$ and $I$ are both positive. At an equilibrium the other components are fixed by $S$ and $I$. In every case $P = \mu S/\rho$. When $\alpha_1 = \alpha_2$, $Q = \delta I/(\theta+\rho+\eta)$ and $R = \theta Q/\rho$. When $\alpha_1 < \alpha_2$, $Q = 0$, $\tilde Q = \delta I/\theta$ and $R = \delta I/\rho$. When $\alpha_1 > \alpha_2$, $Q = \delta I/(\rho+\eta)$, $\tilde Q = \theta Q$, $R = 0$ and $\tilde R = -\theta Q$.

**Theorem.** For the two-sided fractional SEIQRP model, in each of the three cases, an endemic equilibrium exists iff $R_0 > 1$.

## Depends on

- [Basic reproduction number from the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

None.

## Sources

- W. Ma, Y. Zhao, L. Guo, Y. Chen, "Qualitative and quantitative analysis of the COVID-19 pandemic by a two-side fractional-order compartmental model", ISA Transactions (2022), Section 4 (Dynamical analysis), equilibrium points of systems (12), (23) and (26), <https://doi.org/10.1016/j.isatra.2022.01.008>, PMCID PMC8753533.
