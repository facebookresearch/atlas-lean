# Well-posedness of the stochastic SEIQR model

This page asks whether the stochastic SEIQR epidemic model with a general incidence function, driven by independent Brownian noise in each compartment, has a solution for all time from every positive initial state, whether that solution is unique, and whether its components stay positive.

**Model.** Susceptible $S$, exposed $E$, infectious $I$, quarantined $Q$ and recovered $R$ individuals evolve under independent standard Brownian motions $B_1, \dots, B_5$:

$$\begin{aligned}
dS &= \big[b - \beta S\,h(I) - (\eta + \mu + d_3)S\big]dt + \sigma_1 S\,dB_1,\\
dE &= \big[\beta S\,h(I) - (\lambda + \mu + d_2)E\big]dt + \sigma_2 E\,dB_2,\\
dI &= \big[\lambda E - (\mu + \nu + \gamma + d_1)I\big]dt + \sigma_3 I\,dB_3,\\
dQ &= \big[d_3 S + d_2 E + d_1 I - (\mu + \tau)Q\big]dt + \sigma_4 Q\,dB_4,\\
dR &= \big[\eta S + \tau Q + \gamma I - \mu R\big]dt + \sigma_5 R\,dB_5,
\end{aligned}$$

with noise intensities $\sigma_1, \dots, \sigma_5 > 0$ (the source's $\sigma_i^2 > 0$) and positive constants: recruitment $b$, transmission $\beta$, natural death $\mu$, vaccination $\eta$, quarantine rates $d_1, d_2, d_3$, latency exit $\lambda$, disease death $\nu$, recovery $\gamma$ and quarantine release $\tau$. The incidence $h$ is nonnegative and $C^2$ on $[0,\infty)$, with $h(0) = 0$, $h'(0) > 0$ and $h(I)/I$ non-increasing on $I > 0$, so that $h(I) \le h'(0)I$ (for instance $h(x) = x/(1 + 0.01x)$; $h(x) = x^2$ is excluded). The state space $\mathbb{R}_+^5 = (0,\infty)^5$ is the open positive orthant.

**Theorem.** For every initial value in $\mathbb{R}_+^5$ there is a unique global solution, which stays in $\mathbb{R}_+^5$ almost surely.

## Proof sketch

Positivity and global existence follow from a Lyapunov function of the form $\sum (x - 1 - \ln x)$ that cannot explode before an exit time.

## Sources

- Brahim Boukanjime and Mohamed Maama, "Stochastic dynamics and probability analysis for a generalized epidemic model with environmental noise", *Chaos, Solitons & Fractals* 199 (2025), 116744, <https://doi.org/10.1016/j.chaos.2025.116744>. Preprint version: arXiv:2412.00405 (2024), Theorem 3.1 (Section 3), <https://doi.org/10.48550/arXiv.2412.00405>.
