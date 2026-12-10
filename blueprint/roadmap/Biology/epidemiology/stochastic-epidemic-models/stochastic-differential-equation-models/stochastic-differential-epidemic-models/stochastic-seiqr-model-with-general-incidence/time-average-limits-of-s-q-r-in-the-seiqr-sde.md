# Time-average limits of S, Q, R in the SEIQR SDE

This page concerns the stochastic SEIQR epidemic model with general incidence in the regime where the infection dies out, and asks what the long-run time averages of the susceptible, quarantined and recovered classes are.

**Model.** Susceptible $S$, exposed $E$, infectious $I$, quarantined $Q$ and recovered $R$ individuals evolve under independent standard Brownian motions $B_1, \dots, B_5$:

$$\begin{aligned}
dS &= \big[b - \beta S\,h(I) - (\eta + \mu + d_3)S\big]dt + \sigma_1 S\,dB_1,\\
dE &= \big[\beta S\,h(I) - (\lambda + \mu + d_2)E\big]dt + \sigma_2 E\,dB_2,\\
dI &= \big[\lambda E - (\mu + \nu + \gamma + d_1)I\big]dt + \sigma_3 I\,dB_3,\\
dQ &= \big[d_3 S + d_2 E + d_1 I - (\mu + \tau)Q\big]dt + \sigma_4 Q\,dB_4,\\
dR &= \big[\eta S + \tau Q + \gamma I - \mu R\big]dt + \sigma_5 R\,dB_5,
\end{aligned}$$

with noise intensities $\sigma_1, \dots, \sigma_5 > 0$ (the source's $\sigma_i^2 > 0$) and positive constants: recruitment $b$, transmission $\beta$, natural death $\mu$, vaccination $\eta$, quarantine rates $d_1, d_2, d_3$, latency exit $\lambda$, disease death $\nu$, recovery $\gamma$ and quarantine release $\tau$. The incidence $h$ is nonnegative and $C^2$ on $[0,\infty)$, with $h(0) = 0$, $h'(0) > 0$ and $h(I)/I$ non-increasing on $I > 0$, so that $h(I) \le h'(0)I$ (for instance $h(x) = x/(1 + 0.01x)$; $h(x) = x^2$ is excluded). The state space $\mathbb{R}_+^5 = (0,\infty)^5$ is the open positive orthant, and $(S, E, I, Q, R)$ is the solution from an initial value in $\mathbb{R}_+^5$.

Write $\tilde S_0 = b/(\eta + \mu + d_3)$ (the disease-free level of $S$) and $\sigma_{\max}^2 = \max_i \sigma_i^2$. For two numbers, $x \wedge y$ is their minimum. For a component $Y$ of the solution, $\langle Y\rangle_t = \frac1t\int_0^t Y(s)\,ds$ is its time average up to time $t$.

**Theorem.** If $\mu > \frac12\sigma_{\max}^2$ and $\sigma_2^2 \wedge \sigma_3^2 > 4\big(\beta h'(0)\tilde S_0 - \mu\big)$ (the hypotheses of [Exponential extinction of E+I in the SEIQR SDE](exponential-extinction-of-e-i-in-the-seiqr-sde.md)), then the time averages $\langle S\rangle_t \to \tilde S_0$, $\langle Q\rangle_t \to \dfrac{b\,d_3}{(\mu + \tau)(\eta + \mu + d_3)}$, $\langle R\rangle_t \to \dfrac{b\,[\eta(\mu + \tau) + \tau d_3]}{\mu(\eta + \mu + d_3)(\mu + \tau)}$ almost surely.

## Proof sketch

The source's statement of Theorem 5.1 (arXiv:2412.00405) prints the noise hypothesis as $\sigma_1^2 \wedge \sigma_3^2$; its proof uses $\sigma_2^2 \wedge \sigma_3^2$ throughout, which is the hypothesis that makes the stated rate negative, and is the one stated here.

## Depends on

- [Exponential extinction of E+I in the SEIQR SDE](exponential-extinction-of-e-i-in-the-seiqr-sde.md)

## Proof depends on

- [Exponential extinction of E+I in the SEIQR SDE](exponential-extinction-of-e-i-in-the-seiqr-sde.md)

## Sources

- Brahim Boukanjime and Mohamed Maama, "Stochastic dynamics and probability analysis for a generalized epidemic model with environmental noise", *Chaos, Solitons & Fractals* 199 (2025), 116744, <https://doi.org/10.1016/j.chaos.2025.116744>. Preprint version: arXiv:2412.00405 (2024), Corollary 1 (Section 5), <https://doi.org/10.48550/arXiv.2412.00405>.
