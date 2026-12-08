# Disease-free threshold of commensurate SEIQRP

This page asks when the disease-free equilibrium of the commensurate fractional SEIQRP model is stable. In this model all compartments share one Caputo order, and the answer is given in terms of the basic reproduction number $R_0$.

**Fractional calculus.** For $0 < \alpha < 1$ the Caputo derivative is ${}^C D^\alpha_{0,t}f(t) = \frac{1}{\Gamma(1-\alpha)}\int_0^t (t-s)^{-\alpha}f'(s)\,ds$, with $\Gamma$ the Gamma function.

**Model.** The compartments are $S$ (susceptible), $E$ (exposed), $I$ (infectious), $Q$ (quarantined), $R$ (recovered) and $P$ (protected). All parameters are positive: $\Lambda$ inflow, $\beta_1,\beta_2$ transmission by exposed and infectious individuals, $\mu$ protection, $\rho$ natural death, $\gamma^{-1}$ latency, $\delta$ quarantine, $\theta$ recovery, $\eta$ disease death. The two-sided fractional model (the source's model (8)) has orders $\alpha_1, \alpha_2$, and the commensurate case is $\alpha_1 = \alpha_2 = \alpha$ with $0 < \alpha < 1$. Then the recovery term $\theta D^{\alpha_1-\alpha_2}Q$ is the flow $\theta Q$, and the model reads

$$\begin{aligned}
{}^C D^{\alpha} S &= \Lambda - \beta_1 SE - \beta_2 SI - (\mu+\rho)S, & {}^C D^{\alpha} E &= \beta_1 SE + \beta_2 SI - (\gamma+\rho)E, & {}^C D^{\alpha} I &= \gamma E - (\delta+\rho)I,\\
{}^C D^{\alpha} Q &= \delta I - (\theta+\rho+\eta)Q, & {}^C D^{\alpha} R &= \theta Q - \rho R, & {}^C D^{\alpha} P &= \mu S - \rho P.
\end{aligned}$$

Its basic reproduction number is

$$R_0 = \frac{\Lambda\big(\beta_1(\delta+\rho) + \beta_2\gamma\big)}{(\gamma+\rho)(\delta+\rho)(\mu+\rho)} .$$

**Theorem.** In the commensurate case the disease-free equilibrium $P_F = (\Lambda/(\mu+\rho),0,0,0,0,\mu\Lambda/(\rho(\mu+\rho)))$ is locally asymptotically stable if $R_0 < 1$ and unstable if $R_0 > 1$.

## Depends on

- [Basic reproduction number from the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [Incommensurate linear stability criterion](incommensurate-linear-stability-criterion.md)

## Expansion

At $P_F$ the infected subsystem $(E,I)$ has new-infection matrix $F = \begin{pmatrix}\beta_1 S^* & \beta_2 S^*\\ 0 & 0\end{pmatrix}$ and transition matrix $V = \begin{pmatrix}\gamma+\rho & 0\\ -\gamma & \delta+\rho\end{pmatrix}$ with $S^* = \Lambda/(\mu+\rho)$, and $R_0 = \rho(FV^{-1}) = \frac{\beta_1S^*}{\gamma+\rho} + \frac{\beta_2\gamma S^*}{(\gamma+\rho)(\delta+\rho)}$. The remaining Jacobian blocks are triangular with negative diagonal, so in the commensurate case all eigenvalues are real negative or have $|\arg\lambda| > \alpha\pi/2$ exactly when the $(E,I)$ block is Hurwitz, i.e. $R_0 < 1$; for $R_0 > 1$ a positive real eigenvalue violates every sector condition.

## Sources

- W. Ma, Y. Zhao, L. Guo, Y. Chen, "Qualitative and quantitative analysis of the COVID-19 pandemic by a two-side fractional-order compartmental model", ISA Transactions (2022), Theorem 3, <https://doi.org/10.1016/j.isatra.2022.01.008>, PMCID PMC8753533.
