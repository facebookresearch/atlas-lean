# Full infection without intervention, ergodic rate

This page concerns an SI epidemic with no intervention, so the transmission rate is a positive ergodic Markov process. It asks whether the cumulative infection pressure stays bounded and what fraction of the population stays susceptible in the long run.

**Model.** In a closed population let $S_t \in [0,1]$ be the susceptible fraction of an SI epidemic with random transmission rate $\beta_t = \varphi(t)P_t$:

$$\frac{dS_t}{dt} = -\beta_t S_t(1 - S_t), \qquad S_0 = s_0 \in (0,1),$$

where $\varphi > 0$ is a deterministic intervention profile and $(P_t)_{t\ge0}$ a positive stochastic process describing the uncontrolled infection rate. Let $H_t = \int_0^t \beta_s\,ds$ be the **integrated transmission intensity**, $H_\infty = \lim_{t\to\infty} H_t$ (the limit exists because $H_t$ is non-decreasing) and $S_\infty = \lim_{t\to\infty} S_t$ the final susceptible fraction. The mean of a stationary law $\pi$ of $P$ is $\int_0^\infty x\,\pi(dx)$.

**Theorem.** If $\varphi \equiv 1$ and $P$ is an ergodic Markov process with a unique stationary law $\pi$ on $(0,\infty)$ of finite positive mean, then $H_\infty = \infty$ a.s. and $S_\infty = 0$ a.s.

## Proof sketch

The SI equation is logistic in the random clock $H_t$, so all long-run questions reduce to whether $H_\infty$ is finite. Without intervention the ergodic theorem gives $H_t/t \to \int x\,\pi(dx) > 0$.

## Sources

- León A. Valencia, Raúl Alejandro Morán-Vásquez and Duván H. Cataño Salazar, "Modeling transmission intensity in SI epidemics via CIR and Jacobi processes: Asymptotic results and preliminary intervention strategies", *Mathematical Biosciences and Engineering* 23 (2026), 1995–2017, <https://doi.org/10.3934/mbe.2026073>. Preprint version: arXiv:2604.02224 (2026), Theorem 2.3, <https://doi.org/10.48550/arXiv.2604.02224>.
