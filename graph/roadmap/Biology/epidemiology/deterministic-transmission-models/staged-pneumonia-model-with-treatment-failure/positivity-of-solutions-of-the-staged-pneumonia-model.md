# Positivity of solutions of the staged pneumonia model

This page is about whether the solutions of a staged pneumonia model with treatment and treatment failure stay biologically meaningful, that is, whether no compartment ever becomes negative.

**Model.** Let $S, E, I_1, I_2, R \ge 0$ (susceptible, exposed, first-stage infective, second-stage infective, recovered), $N = S + E + I_1 + I_2 + R$, and let all parameters be positive except $u, p \in [0,1]$: recruitment $\Lambda$, natural death $\mu$, transmission rates $\beta_1, \beta_2$ from $I_1, I_2$, latency exit $\alpha$, treatment coverage $u$ of $I_1$ with treatment rate $\delta$ and success probability $p$, untreated progression $\xi$ from $I_1$ to $I_2$, recovery $\gamma$ and extra death $\epsilon$ in $I_2$, waning immunity $\eta$:

$$\begin{aligned}
\dot S &= \Lambda - \frac{S(\beta_1 I_1 + \beta_2 I_2)}{N} + \eta R - \mu S,\\
\dot E &= \frac{S(\beta_1 I_1 + \beta_2 I_2)}{N} - (\mu+\alpha) E,\\
\dot I_1 &= \alpha E - \big(u\delta + (1-u)\xi + \mu\big) I_1,\\
\dot I_2 &= \big((1-p)u\delta + (1-u)\xi\big) I_1 - (\mu+\gamma+\epsilon) I_2,\\
\dot R &= p u \delta I_1 + \gamma I_2 - (\mu+\eta) R.
\end{aligned}$$

**Theorem.** For every initial condition with $S(0) > 0$ and $E(0), I_1(0), I_2(0), R(0) \ge 0$, the solution stays in the nonnegative orthant $\mathbb{R}^5_{+}$ for all $t > 0$: the nonnegative orthant is forward invariant.

## Depends on

None.

## Proof depends on

None.

## Expansion

On each face of the orthant the rate of the vanishing compartment is nonnegative: $\dot S = \Lambda + \eta R > 0$ where $S = 0$, $\dot E = S(\beta_1 I_1 + \beta_2 I_2)/N \ge 0$ where $E = 0$, $\dot I_1 = \alpha E \ge 0$ where $I_1 = 0$, $\dot I_2 = \big((1-p)u\delta + (1-u)\xi\big) I_1 \ge 0$ where $I_2 = 0$, and $\dot R = p u \delta I_1 + \gamma I_2 \ge 0$ where $R = 0$. So the vector field points into the orthant on its boundary.

## Sources

- Dipo Aldila, Nadya Awdinda, Fatmawati, Faishal F. Herdicho, Meksianis Z. Ndii, Chidozie W. Chukwu, "Optimal control of pneumonia transmission model with seasonal factor: Learning from Jakarta incidence data", *Heliyon*, article e18096 (2023), Theorem 1 (Section 2.2). <https://doi.org/10.1016/j.heliyon.2023.e18096>. PMCID: PMC10375561.
