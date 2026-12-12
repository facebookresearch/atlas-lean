# Boundedness of solutions of the staged pneumonia model

This page is about the long-run size of the population in a staged pneumonia model with treatment and treatment failure: solutions with nonnegative initial values stay bounded and end up in a region set by the recruitment and natural death rates.

**Model.** Let $S, E, I_1, I_2, R \ge 0$ (susceptible, exposed, first-stage infective, second-stage infective, recovered), $N = S + E + I_1 + I_2 + R$, and let all parameters be positive except $u, p \in [0,1]$: recruitment $\Lambda$, natural death $\mu$, transmission rates $\beta_1, \beta_2$ from $I_1, I_2$, latency exit $\alpha$, treatment coverage $u$ of $I_1$ with treatment rate $\delta$ and success probability $p$, untreated progression $\xi$ from $I_1$ to $I_2$, recovery $\gamma$ and extra death $\epsilon$ in $I_2$, waning immunity $\eta$:

$$\begin{aligned}
\dot S &= \Lambda - \frac{S(\beta_1 I_1 + \beta_2 I_2)}{N} + \eta R - \mu S,\\
\dot E &= \frac{S(\beta_1 I_1 + \beta_2 I_2)}{N} - (\mu+\alpha) E,\\
\dot I_1 &= \alpha E - \big(u\delta + (1-u)\xi + \mu\big) I_1,\\
\dot I_2 &= \big((1-p)u\delta + (1-u)\xi\big) I_1 - (\mu+\gamma+\epsilon) I_2,\\
\dot R &= p u \delta I_1 + \gamma I_2 - (\mu+\eta) R.
\end{aligned}$$

**Theorem.** Let $\sigma > 0$ and $\Gamma = \{(S, E, I_1, I_2, R) \in \mathbb{R}^5_{+} : 0 \le S + E + I_1 + I_2 + R \le \Lambda/\mu + \sigma\}$. Every solution with $S(0) > 0$ and $E(0), I_1(0), I_2(0), R(0) \ge 0$ is uniformly bounded, and it enters $\Gamma$ after a finite time: $N$ satisfies $\dot N = \Lambda - \mu N - \epsilon I_2 \le \Lambda - \mu N$, so $N(t) \le \Lambda/\mu + \big(N(0) - \Lambda/\mu\big)e^{-\mu t}$.

## Depends on

None.

## Proof depends on

- [Positivity of solutions of the staged pneumonia model](positivity-of-solutions-of-the-staged-pneumonia-model.md)

## Expansion

Summing the five equations gives $\dot N = \Lambda - \mu N - \epsilon I_2$, and $I_2 \ge 0$ along solutions by positivity. Comparing with $\dot M = \Lambda - \mu M$ gives the bound on $N(t)$: if $N(0) > \Lambda/\mu$, the bound decreases to $\Lambda/\mu$, and if $N(0) \le \Lambda/\mu$, then $N(t) \le \Lambda/\mu$ for all $t \ge 0$.

## Sources

- Dipo Aldila, Nadya Awdinda, Fatmawati, Faishal F. Herdicho, Meksianis Z. Ndii, Chidozie W. Chukwu, "Optimal control of pneumonia transmission model with seasonal factor: Learning from Jakarta incidence data", *Heliyon*, article e18096 (2023), Theorem 2 (Section 2.2). <https://doi.org/10.1016/j.heliyon.2023.e18096>. PMCID: PMC10375561.
