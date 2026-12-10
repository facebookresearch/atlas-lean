# Ultimate boundedness and permanence of SEIQR SDE

This page concerns the long-run size of the solution of the stochastic SEIQR epidemic model with general incidence: whether, uniformly in the initial state, the solution stays bounded in probability and stays away from zero in probability as time grows.

**Model.** Susceptible $S$, exposed $E$, infectious $I$, quarantined $Q$ and recovered $R$ individuals evolve under independent standard Brownian motions $B_1, \dots, B_5$:

$$\begin{aligned}
dS &= \big[b - \beta S\,h(I) - (\eta + \mu + d_3)S\big]dt + \sigma_1 S\,dB_1,\\
dE &= \big[\beta S\,h(I) - (\lambda + \mu + d_2)E\big]dt + \sigma_2 E\,dB_2,\\
dI &= \big[\lambda E - (\mu + \nu + \gamma + d_1)I\big]dt + \sigma_3 I\,dB_3,\\
dQ &= \big[d_3 S + d_2 E + d_1 I - (\mu + \tau)Q\big]dt + \sigma_4 Q\,dB_4,\\
dR &= \big[\eta S + \tau Q + \gamma I - \mu R\big]dt + \sigma_5 R\,dB_5,
\end{aligned}$$

with noise intensities $\sigma_1, \dots, \sigma_5 > 0$ (the source's $\sigma_i^2 > 0$) and positive constants: recruitment $b$, transmission $\beta$, natural death $\mu$, vaccination $\eta$, quarantine rates $d_1, d_2, d_3$, latency exit $\lambda$, disease death $\nu$, recovery $\gamma$ and quarantine release $\tau$. The incidence $h$ is nonnegative and $C^2$ on $[0,\infty)$, with $h(0) = 0$, $h'(0) > 0$ and $h(I)/I$ non-increasing on $I > 0$, so that $h(I) \le h'(0)I$ (for instance $h(x) = x/(1 + 0.01x)$; $h(x) = x^2$ is excluded). The state space $\mathbb{R}_+^5 = (0,\infty)^5$ is the open positive orthant.

Write $X(t) = X(t, X_0) = (S(t), E(t), I(t), Q(t), R(t))$ for the unique global solution started at $X_0 \in \mathbb{R}_+^5$, and $\|\cdot\|$ for the Euclidean norm on $\mathbb{R}^5$. Following the source, the solution is *stochastically ultimately bounded* if for every $\epsilon \in (0,1)$ there is a constant $\chi = \chi(\epsilon) > 0$ such that $\limsup_{t\to\infty} \mathbb{P}(\|X(t, X_0)\| > \chi) < \epsilon$ for every initial value $X_0 \in \mathbb{R}_+^5$. It is *stochastically persistent* if for every $\epsilon \in (0,1)$ there is a constant $\kappa = \kappa(\epsilon) > 0$ such that $\liminf_{t\to\infty} \mathbb{P}(\|X(t, X_0)\| \ge \kappa) \ge 1 - \epsilon$ for every initial value $X_0 \in \mathbb{R}_+^5$. It is *stochastically permanent* if it is both stochastically ultimately bounded and stochastically persistent.

**Theorem.** The solution is stochastically ultimately bounded and stochastically permanent: for every $\epsilon \in (0,1)$ there are constants $0 < \kappa = \kappa(\epsilon) < \chi = \chi(\epsilon)$, independent of the initial value, such that for every initial value $X_0 \in \mathbb{R}_+^5$ the solution $X(t) = X(t, X_0)$ satisfies $\limsup_{t\to\infty} \mathbb{P}(\|X(t)\| > \chi) < \epsilon$ and $\liminf_{t\to\infty} \mathbb{P}(\|X(t)\| \ge \kappa) \ge 1 - \epsilon$.

## Proof sketch

Permanence uses moment bounds from Young's and Chebyshev's inequalities.

## Sources

- Brahim Boukanjime and Mohamed Maama, "Stochastic dynamics and probability analysis for a generalized epidemic model with environmental noise", *Chaos, Solitons & Fractals* 199 (2025), 116744, <https://doi.org/10.1016/j.chaos.2025.116744>. Preprint version: arXiv:2412.00405 (2024), Definitions 1–3 and Theorem 4.1 (Section 4), <https://doi.org/10.48550/arXiv.2412.00405>.
