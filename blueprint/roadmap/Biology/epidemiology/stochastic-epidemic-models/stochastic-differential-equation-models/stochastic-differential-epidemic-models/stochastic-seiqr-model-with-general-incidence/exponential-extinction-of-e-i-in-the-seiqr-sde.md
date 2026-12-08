# Exponential extinction of E+I in the SEIQR SDE

This page asks when the infection dies out in the stochastic SEIQR epidemic model with general incidence, and at what exponential rate the total size of the exposed and infectious classes then decays.

**Model.** Susceptible $S$, exposed $E$, infectious $I$, quarantined $Q$ and recovered $R$ individuals evolve under independent standard Brownian motions $B_1, \dots, B_5$:

$$\begin{aligned}
dS &= \big[b - \beta S\,h(I) - (\eta + \mu + d_3)S\big]dt + \sigma_1 S\,dB_1,\\
dE &= \big[\beta S\,h(I) - (\lambda + \mu + d_2)E\big]dt + \sigma_2 E\,dB_2,\\
dI &= \big[\lambda E - (\mu + \nu + \gamma + d_1)I\big]dt + \sigma_3 I\,dB_3,\\
dQ &= \big[d_3 S + d_2 E + d_1 I - (\mu + \tau)Q\big]dt + \sigma_4 Q\,dB_4,\\
dR &= \big[\eta S + \tau Q + \gamma I - \mu R\big]dt + \sigma_5 R\,dB_5,
\end{aligned}$$

with noise intensities $\sigma_1, \dots, \sigma_5 > 0$ (the source's $\sigma_i^2 > 0$) and positive constants: recruitment $b$, transmission $\beta$, natural death $\mu$, vaccination $\eta$, quarantine rates $d_1, d_2, d_3$, latency exit $\lambda$, disease death $\nu$, recovery $\gamma$ and quarantine release $\tau$. The incidence $h$ is nonnegative and $C^2$ on $[0,\infty)$, with $h(0) = 0$, $h'(0) > 0$ and $h(I)/I$ non-increasing on $I > 0$, so that $h(I) \le h'(0)I$ (for instance $h(x) = x/(1 + 0.01x)$; $h(x) = x^2$ is excluded). The state space $\mathbb{R}_+^5 = (0,\infty)^5$ is the open positive orthant, and $(S, E, I, Q, R)$ is the solution from an initial value in $\mathbb{R}_+^5$.

Write $\tilde S_0 = b/(\eta + \mu + d_3)$ (the disease-free level of $S$) and $\sigma_{\max}^2 = \max_i \sigma_i^2$. For two numbers, $x \wedge y$ is their minimum, and $\ln$ is the natural logarithm.

**Theorem.** If $\mu > \frac12\sigma_{\max}^2$ and $\sigma_2^2 \wedge \sigma_3^2 > 4\big(\beta h'(0)\tilde S_0 - \mu\big)$, then almost surely

$$\limsup_{t\to\infty}\frac{\ln\big(E(t) + I(t)\big)}{t} \le \beta h'(0)\tilde S_0 - \mu - \frac{\sigma_2^2 \wedge \sigma_3^2}{4} < 0.$$

## Proof sketch

For extinction, Itô's formula applied to $\ln(E + I)$ the bound $h(I) \le h'(0)I$, and the comparison $S(t) \lesssim \tilde S_0$ (the disease-free level) give a growth rate bounded by the linearized force of infection $\beta h'(0)\tilde S_0$ minus mortality and a noise correction; the strong law for the martingale terms closes the argument. The source's statement of Theorem 5.1 (arXiv:2412.00405) prints the noise hypothesis as $\sigma_1^2 \wedge \sigma_3^2$; its proof uses $\sigma_2^2 \wedge \sigma_3^2$ throughout, which is the hypothesis that makes the stated rate negative, and is the one stated here.

## Sources

- Brahim Boukanjime and Mohamed Maama, "Stochastic dynamics and probability analysis for a generalized epidemic model with environmental noise", *Chaos, Solitons & Fractals* 199 (2025), 116744, <https://doi.org/10.1016/j.chaos.2025.116744>. Preprint version: arXiv:2412.00405 (2024), Theorem 5.1 (Section 5), <https://doi.org/10.48550/arXiv.2412.00405>.
