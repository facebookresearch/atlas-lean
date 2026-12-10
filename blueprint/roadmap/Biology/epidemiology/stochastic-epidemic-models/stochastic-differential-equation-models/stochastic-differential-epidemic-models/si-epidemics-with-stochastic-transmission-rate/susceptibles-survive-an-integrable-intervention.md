# Susceptibles survive an integrable intervention

This page concerns an SI epidemic whose random transmission rate is damped by a deterministic public-health intervention of finite total weight. It asks whether part of the population escapes infection in the long run.

**Model.** In a closed population let $S_t \in [0,1]$ be the susceptible fraction of an SI epidemic with random transmission rate $\beta_t = \varphi(t)P_t$:

$$\frac{dS_t}{dt} = -\beta_t S_t(1 - S_t), \qquad S_0 = s_0 \in (0,1),$$

where $\varphi > 0$ is a deterministic intervention profile and $(P_t)_{t\ge0}$ a positive stochastic process describing the uncontrolled infection rate. Let $H_t = \int_0^t \beta_s\,ds$ be the **integrated transmission intensity**, $H_\infty = \lim_{t\to\infty} H_t$ (the limit exists because $H_t$ is non-decreasing) and $S_\infty = \lim_{t\to\infty} S_t$ the final susceptible fraction.

**Theorem.** If $\int_0^\infty \varphi(s)\,ds < \infty$ and $P$ has a.s. continuous positive paths with $\sup_t \mathbb E[P_t] < \infty$, then $H_\infty < \infty$ a.s. and $S_\infty \in (0, s_0)$ a.s.: a positive fraction escapes infection.

## Proof sketch

The SI equation is logistic in the random clock $H_t$, so all long-run questions reduce to whether $H_\infty$ is finite. An integrable intervention with bounded-mean $P$ gives $\mathbb E[H_\infty] < \infty$.

## Sources

- León A. Valencia, Raúl Alejandro Morán-Vásquez and Duván H. Cataño Salazar, "Modeling transmission intensity in SI epidemics via CIR and Jacobi processes: Asymptotic results and preliminary intervention strategies", *Mathematical Biosciences and Engineering* 23 (2026), 1995–2017, <https://doi.org/10.3934/mbe.2026073>. Preprint version: arXiv:2604.02224 (2026), Theorem 2.2, <https://doi.org/10.48550/arXiv.2604.02224>.
