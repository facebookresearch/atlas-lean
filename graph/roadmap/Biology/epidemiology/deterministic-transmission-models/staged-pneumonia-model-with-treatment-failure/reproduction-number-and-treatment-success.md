# Reproduction number and treatment success

This page asks how the reproduction number of a staged pneumonia model with treatment and treatment failure responds to the probability that treating a first-stage infective succeeds.

**Model.** Let $S, E, I_1, I_2, R \ge 0$ (susceptible, exposed, first-stage infective, second-stage infective, recovered), $N = S + E + I_1 + I_2 + R$, and let all parameters be positive except $u, p \in [0,1]$: recruitment $\Lambda$, natural death $\mu$, transmission rates $\beta_1, \beta_2$ from $I_1, I_2$, latency exit $\alpha$, treatment coverage $u$ of $I_1$ with treatment rate $\delta$ and success probability $p$, untreated progression $\xi$ from $I_1$ to $I_2$, recovery $\gamma$ and extra death $\epsilon$ in $I_2$, waning immunity $\eta$:

$$\begin{aligned}
\dot S &= \Lambda - \frac{S(\beta_1 I_1 + \beta_2 I_2)}{N} + \eta R - \mu S,\\
\dot E &= \frac{S(\beta_1 I_1 + \beta_2 I_2)}{N} - (\mu+\alpha) E,\\
\dot I_1 &= \alpha E - \big(u\delta + (1-u)\xi + \mu\big) I_1,\\
\dot I_2 &= \big((1-p)u\delta + (1-u)\xi\big) I_1 - (\mu+\gamma+\epsilon) I_2,\\
\dot R &= p u \delta I_1 + \gamma I_2 - (\mu+\eta) R.
\end{aligned}$$

Write $k_1 = u\delta + (1-u)\xi + \mu$ and $k_2 = \mu+\gamma+\epsilon$. Let $R_0 = R_1 + R_2$ be the next-generation reproduction number at the pneumonia-free equilibrium $(\Lambda/\mu, 0, 0, 0, 0)$, where

$$R_1 = \frac{\beta_1 \alpha}{(\alpha+\mu) k_1}, \qquad R_2 = \frac{\beta_2\, \alpha\, \big((1-p)u\delta + (1-u)\xi\big)}{(\alpha+\mu)\, k_1\, k_2}.$$

**Lemma.** $R_0$ is nonincreasing in the treatment success probability $p$, strictly decreasing when $\beta_2 u \delta > 0$.

## Depends on

- [Staged pneumonia model reproduction number](staged-pneumonia-model-reproduction-number.md)

## Proof depends on

None.

## Expansion

This follows because $p$ enters $R_0$ only through the factor $(1-p)u\delta$ in $R_2$.

## Sources

- Dipo Aldila, Nadya Awdinda, Fatmawati, Faishal F. Herdicho, Meksianis Z. Ndii, Chidozie W. Chukwu, "Optimal control of pneumonia transmission model with seasonal factor: Learning from Jakarta incidence data", *Heliyon*, article e18096 (2023), expression of $R_0$ as $R_1 + R_2$ after Theorem 4, and the discussion of Fig. 8. <https://doi.org/10.1016/j.heliyon.2023.e18096>. PMCID: PMC10375561.
