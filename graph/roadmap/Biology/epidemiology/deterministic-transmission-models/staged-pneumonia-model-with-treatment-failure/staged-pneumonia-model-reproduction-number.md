# Staged pneumonia model reproduction number

This page defines the threshold quantity of a five-compartment pneumonia model with two infective stages, partial treatment of first-stage infectives and treatment failure. It gives the pneumonia-free equilibrium and the next-generation reproduction number, split by the infective stage in which the secondary infections occur.

**Model.** Let $S, E, I_1, I_2, R \ge 0$ (susceptible, exposed, first-stage infective, second-stage infective, recovered), $N = S + E + I_1 + I_2 + R$, and let all parameters be positive except $u, p \in [0,1]$: recruitment $\Lambda$, natural death $\mu$, transmission rates $\beta_1, \beta_2$ from $I_1, I_2$, latency exit $\alpha$, treatment coverage $u$ of $I_1$ with treatment rate $\delta$ and success probability $p$, untreated progression $\xi$ from $I_1$ to $I_2$, recovery $\gamma$ and extra death $\epsilon$ in $I_2$, waning immunity $\eta$:

$$\begin{aligned}
\dot S &= \Lambda - \frac{S(\beta_1 I_1 + \beta_2 I_2)}{N} + \eta R - \mu S,\\
\dot E &= \frac{S(\beta_1 I_1 + \beta_2 I_2)}{N} - (\mu+\alpha) E,\\
\dot I_1 &= \alpha E - \big(u\delta + (1-u)\xi + \mu\big) I_1,\\
\dot I_2 &= \big((1-p)u\delta + (1-u)\xi\big) I_1 - (\mu+\gamma+\epsilon) I_2,\\
\dot R &= p u \delta I_1 + \gamma I_2 - (\mu+\eta) R.
\end{aligned}$$

Write $k_1 = u\delta + (1-u)\xi + \mu$ and $k_2 = \gamma + \mu + \epsilon$, the rates at which individuals leave $I_1$ and $I_2$; the source writes both out in full in Equation (3).

**Definition.** The pneumonia-free equilibrium is $E_0 = (\Lambda/\mu, 0, 0, 0, 0)$, and the next-generation reproduction number is

$$R_0 = R_1 + R_2, \qquad R_1 = \frac{\beta_1 \alpha}{(\alpha+\mu) k_1}, \qquad R_2 = \frac{\beta_2\, \alpha\, \big((1-p)u\delta + (1-u)\xi\big)}{(\alpha+\mu)\, k_1\, k_2},$$

where $R_1$ and $R_2$ are the secondary infections produced while in stage 1 and stage 2.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

None.

## Expansion

With $F$ the new-infection matrix (nonzero only in the $E$ row) and $V$ the transition matrix on $(E, I_1, I_2)$, $R_0 = \rho(FV^{-1})$ is the expected number of new infections from one exposed individual. It reaches $I_1$ with probability $\alpha/(\alpha+\mu)$, infects at rate $\beta_1$ for mean time $1/k_1$, moves to $I_2$ with probability $((1-p)u\delta + (1-u)\xi)/k_1$, and there infects at rate $\beta_2$ for mean time $1/k_2$.

## Sources

- Dipo Aldila, Nadya Awdinda, Fatmawati, Faishal F. Herdicho, Meksianis Z. Ndii, Chidozie W. Chukwu, "Optimal control of pneumonia transmission model with seasonal factor: Learning from Jakarta incidence data", *Heliyon*, article e18096 (2023), Section 3.1, Equation (3); split into $R_1$ and $R_2$ in Section 3.5. <https://doi.org/10.1016/j.heliyon.2023.e18096>. PMCID: PMC10375561.
