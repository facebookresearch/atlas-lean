# Stability of the pneumonia-free equilibrium

This page is about the local stability of the pneumonia-free equilibrium of a staged pneumonia model with treatment and treatment failure, and how the next-generation reproduction number and the Routh–Hurwitz coefficients of the linearized infected subsystem decide it.

**Model.** Let $S, E, I_1, I_2, R \ge 0$ (susceptible, exposed, first-stage infective, second-stage infective, recovered), $N = S + E + I_1 + I_2 + R$, and let all parameters be positive except $u, p \in [0,1]$: recruitment $\Lambda$, natural death $\mu$, transmission rates $\beta_1, \beta_2$ from $I_1, I_2$, latency exit $\alpha$, treatment coverage $u$ of $I_1$ with treatment rate $\delta$ and success probability $p$, untreated progression $\xi$ from $I_1$ to $I_2$, recovery $\gamma$ and extra death $\epsilon$ in $I_2$, waning immunity $\eta$:

$$\begin{aligned}
\dot S &= \Lambda - \frac{S(\beta_1 I_1 + \beta_2 I_2)}{N} + \eta R - \mu S,\\
\dot E &= \frac{S(\beta_1 I_1 + \beta_2 I_2)}{N} - (\mu+\alpha) E,\\
\dot I_1 &= \alpha E - \big(u\delta + (1-u)\xi + \mu\big) I_1,\\
\dot I_2 &= \big((1-p)u\delta + (1-u)\xi\big) I_1 - (\mu+\gamma+\epsilon) I_2,\\
\dot R &= p u \delta I_1 + \gamma I_2 - (\mu+\eta) R.
\end{aligned}$$

Write $k_1 = u\delta + (1-u)\xi + \mu$ and $k_2 = \mu+\gamma+\epsilon$. Let $E_0 = (\Lambda/\mu, 0, 0, 0, 0)$ be the pneumonia-free equilibrium and $R_0 = R_1 + R_2$ its next-generation reproduction number, where

$$R_1 = \frac{\beta_1 \alpha}{(\alpha+\mu) k_1}, \qquad R_2 = \frac{\beta_2\, \alpha\, \big((1-p)u\delta + (1-u)\xi\big)}{(\alpha+\mu)\, k_1\, k_2}.$$

The Jacobian of the infected subsystem $(E, I_1, I_2)$ at $E_0$ is

$$J = \begin{pmatrix} -(\alpha+\mu) & \beta_1 & \beta_2 \\ \alpha & -k_1 & 0 \\ 0 & (1-p)u\delta + (1-u)\xi & -k_2 \end{pmatrix},$$

and $a_2, a_1, a_0$ are the coefficients of its characteristic polynomial $\det(\lambda I - J) = \lambda^3 + a_2\lambda^2 + a_1\lambda + a_0$:

$$a_2 = \alpha+\mu+k_1+k_2, \qquad a_1 = (\alpha+\mu)(k_1+k_2) + k_1 k_2 - \beta_1\alpha, \qquad a_0 = (\alpha+\mu)\,k_1\,k_2\,(1-R_0).$$

**Theorem.** $E_0$ is locally asymptotically stable if $R_0 < 1$ and $a_2 a_1 > a_0$, and unstable if $R_0 > 1$.

## Depends on

- [Staged pneumonia model reproduction number](staged-pneumonia-model-reproduction-number.md)

## Proof depends on

- [$R_0$ as a threshold for the linearized infected subsystem](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md)
- [Unstable mode of the infected subsystem exactly when $R_0 > 1$](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/exists-re-pos-iff-one-lt-r0.md)

## Expansion

With $F$ the new-infection matrix (nonzero only in the $E$ row) and $V$ the transition matrix on $(E, I_1, I_2)$, $J = F - V$ and $R_0 = \rho(FV^{-1})$. The Jacobian of the full model at $E_0$ factors as $(\lambda+\mu)(\lambda+\eta+\mu)$ times $\det(\lambda I - J)$. By the Routh–Hurwitz criterion, $J$ is Hurwitz exactly when $a_2 > 0$, $a_0 > 0$ and $a_2 a_1 > a_0$. Here $a_2 > 0$ always, and $a_0 > 0$ exactly when $R_0 < 1$. The source's Theorem 3 asks for $R_0 < 1$ and $a_2 a_1 > a_0$ for stability. When $R_0 > 1$, $a_0 < 0$ and $J$ has a positive real eigenvalue. Because the spectral abscissa of $F - V$ is negative exactly when $R_0 < 1$, the condition $a_2 a_1 > a_0$ in fact holds whenever $R_0 < 1$. The source prints $a_1$ in expanded form, and that expansion leaves out the term $2\mu(1-u)\xi$ of the formula above.

## Sources

- Dipo Aldila, Nadya Awdinda, Fatmawati, Faishal F. Herdicho, Meksianis Z. Ndii, Chidozie W. Chukwu, "Optimal control of pneumonia transmission model with seasonal factor: Learning from Jakarta incidence data", *Heliyon*, article e18096 (2023), Theorem 3 (Section 3.3). <https://doi.org/10.1016/j.heliyon.2023.e18096>. PMCID: PMC10375561.
