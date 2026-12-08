# Pathwise solution of the random-rate SI equation

This page concerns the SI epidemic equation in a closed population whose transmission rate is a random process. It asks for the trajectory of the susceptible fraction along each sample path of the rate, and for what determines its long-run value.

**Model.** In a closed population let $S_t \in [0,1]$ be the susceptible fraction of an SI epidemic with random transmission rate $\beta_t = \varphi(t)P_t$:

$$\frac{dS_t}{dt} = -\beta_t S_t(1 - S_t), \qquad S_0 = s_0 \in (0,1),$$

where $\varphi > 0$ is a deterministic intervention profile and $(P_t)_{t\ge0}$ a positive stochastic process describing the uncontrolled infection rate. Let $H_t = \int_0^t \beta_s\,ds$ be the **integrated transmission intensity**, $H_\infty = \lim_{t\to\infty} H_t$ (the limit exists because $H_t$ is non-decreasing) and $S_\infty = \lim_{t\to\infty} S_t$ the final susceptible fraction.

**Proposition.** If $\beta$ has a.s. continuous paths, the equation has the unique global solution
$$S_t = \Big[1 + \Big(\frac{1}{s_0} - 1\Big)e^{H_t}\Big]^{-1},$$
so $S_\infty = [1 + (1/s_0 - 1)e^{H_\infty}]^{-1}$ is determined by $H_\infty \in (0,\infty]$.

## Proof sketch

The SI equation is logistic in the random clock $H_t$, so all long-run questions reduce to whether $H_\infty$ is finite.

## Sources

- León A. Valencia, Raúl Alejandro Morán-Vásquez and Duván H. Cataño Salazar, "Modeling transmission intensity in SI epidemics via CIR and Jacobi processes: Asymptotic results and preliminary intervention strategies", *Mathematical Biosciences and Engineering* 23 (2026), 1995–2017, <https://doi.org/10.3934/mbe.2026073>. Preprint version: arXiv:2604.02224 (2026), Proposition 2.1, <https://doi.org/10.48550/arXiv.2604.02224>.
