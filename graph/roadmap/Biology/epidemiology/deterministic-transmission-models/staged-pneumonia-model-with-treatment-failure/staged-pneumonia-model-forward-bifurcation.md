# Staged pneumonia model forward bifurcation

This page is about how the equilibria of a staged pneumonia model with treatment and treatment failure change as the reproduction number crosses one: which way the endemic equilibrium branches off, and whether it is stable.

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

An endemic equilibrium is an equilibrium of the model other than $E_0$. It is positive when all five of its components $S, E, I_1, I_2, R$ are positive.

**Theorem.** Assume $(1-p)u\delta + (1-u)\xi > 0$, that is, $u = 1$ and $p = 1$ do not both hold. At $R_0 = 1$ the system undergoes a forward (transcritical) bifurcation: no endemic equilibrium bifurcates into $R_0 < 1$, and for $R_0 > 1$ close to $1$ the endemic equilibrium is positive and locally asymptotically stable. Backward bifurcation does not occur for any parameter values.

## Depends on

- [Staged pneumonia model reproduction number](staged-pneumonia-model-reproduction-number.md)

## Proof depends on

- [Stability of the pneumonia-free equilibrium](stability-of-the-pneumonia-free-equilibrium.md)

## Expansion

Take $\beta_2$ as the bifurcation parameter. Under the hypothesis, $R_0$ is strictly increasing in $\beta_2$. The Castillo-Chavez–Song coefficients then satisfy $a < 0$ and $b = \alpha^2\big((1-p)u\delta + (1-u)\xi\big)/k_2 > 0$. If $u = p = 1$, then $\dot I_2 = -k_2 I_2$, so every equilibrium has $I_2 = 0$ and no equilibrium is positive. The hypothesis excludes that case, which the source does not treat separately.

## Sources

- Dipo Aldila, Nadya Awdinda, Fatmawati, Faishal F. Herdicho, Meksianis Z. Ndii, Chidozie W. Chukwu, "Optimal control of pneumonia transmission model with seasonal factor: Learning from Jakarta incidence data", *Heliyon*, article e18096 (2023), Section 3.4, Castillo-Chavez–Song bifurcation analysis and Theorem 4. <https://doi.org/10.1016/j.heliyon.2023.e18096>. PMCID: PMC10375561.
