# Positivity and boundedness of fractional SEIQRP

This page concerns the two-sided fractional SEIQRP model of COVID-19 spread. It asks whether solutions from nonnegative initial data are well defined, stay nonnegative, and stay in or approach a bounded region of total population.

**Fractional calculus.** For $0 < \alpha < 1$ the Caputo derivative is ${}^C D^\alpha_{0,t}f(t) = \frac{1}{\Gamma(1-\alpha)}\int_0^t (t-s)^{-\alpha}f'(s)\,ds$, with $\Gamma$ the Gamma function. For $\beta > 0$ the Riemann–Liouville integral is $I^{\beta}f(t) = \frac{1}{\Gamma(\beta)}\int_0^t (t-s)^{\beta-1}f(s)\,ds$.

**Model.** The compartments are $S$ (susceptible), $E$ (exposed), $I$ (infectious), $Q$ (quarantined), $R$ (recovered) and $P$ (protected). All parameters are positive: $\Lambda$ inflow, $\beta_1,\beta_2$ transmission by exposed and infectious individuals, $\mu$ protection, $\rho$ natural death, $\gamma^{-1}$ latency, $\delta$ quarantine, $\theta$ recovery, $\eta$ disease death. The two-sided fractional model (the source's model (8)) takes rational orders $0 < \alpha_1, \alpha_2 < 1$ and puts the Caputo derivative ${}^C D^{\alpha_1}$ on every compartment. It replaces the recovery flow $\theta Q$ in the $Q$ and $R$ equations by $\theta D^{\alpha_1-\alpha_2}Q$, where $D^{\alpha_1-\alpha_2} = {}^C D^{\alpha_1} I^{\alpha_2}$ with $I^{\alpha_2}$ the Riemann–Liouville integral. This is a fractional integral of order $\alpha_2 - \alpha_1$ when $\alpha_1 < \alpha_2$, and a Caputo derivative of order $\alpha_1 - \alpha_2$ when $\alpha_1 > \alpha_2$:

$$\begin{aligned}
{}^C D^{\alpha_1} S &= \Lambda - \beta_1 SE - \beta_2 SI - (\mu+\rho)S, & {}^C D^{\alpha_1} E &= \beta_1 SE + \beta_2 SI - (\gamma+\rho)E, & {}^C D^{\alpha_1} I &= \gamma E - (\delta+\rho)I,\\
{}^C D^{\alpha_1} Q &= \delta I - \theta D^{\alpha_1-\alpha_2}Q - (\rho+\eta)Q, & {}^C D^{\alpha_1} R &= \theta D^{\alpha_1-\alpha_2}Q - \rho R, & {}^C D^{\alpha_1} P &= \mu S - \rho P.
\end{aligned}$$

**Theorem.** For the two-sided fractional SEIQRP model with rational orders $0 < \alpha_1, \alpha_2 < 1$, the following holds. Solutions from nonnegative data are unique and nonnegative, and the set $\{S+E+I+Q+R+P \le \Lambda/\rho\}$ is positively invariant and attracts every nonnegative solution.

## Depends on

None.

## Proof depends on

- [Uniqueness for Lipschitz fractional systems](uniqueness-for-lipschitz-fractional-systems.md)

## Sources

- W. Ma, Y. Zhao, L. Guo, Y. Chen, "Qualitative and quantitative analysis of the COVID-19 pandemic by a two-side fractional-order compartmental model", ISA Transactions (2022), Theorem 7, <https://doi.org/10.1016/j.isatra.2022.01.008>, PMCID PMC8753533.
