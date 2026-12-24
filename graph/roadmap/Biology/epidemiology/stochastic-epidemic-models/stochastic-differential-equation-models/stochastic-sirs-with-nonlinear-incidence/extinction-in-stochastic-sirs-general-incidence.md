# Extinction in stochastic SIRS, general incidence

This page concerns a stochastic SIRS epidemic model with recruitment, unequal mortalities, a general nonlinear incidence $\beta S G(I)$ and Gaussian white noise in the transmission rate. It asks under which conditions on the noise intensity and the parameters the infection dies out almost surely.

**Model.** With recruitment $A > 0$, mortalities $\mu_1 \le \min\{\mu_2, \mu_3\}$ of susceptible, infectious and recovered individuals, recovery rate $\delta$, loss of immunity rate $\lambda$, and transmission rate perturbed as $\beta \mapsto \beta + \sigma\,\xi(t)$ with Gaussian white noise $\xi$ of intensity $\sigma > 0$, the Itô system is

$$\begin{aligned}
dS &= \big(A - \mu_1 S + \lambda R - \beta S G(I)\big)dt - \sigma S G(I)\,dB(t), \\
dI &= \big(\beta S G(I) - (\mu_2 + \delta) I\big)dt + \sigma S G(I)\,dB(t), \\
dR &= \big(\delta I - (\mu_3 + \lambda) R\big)dt,
\end{aligned}$$

where $B$ is a standard Brownian motion and the incidence function satisfies $G(0) = 0$, $0 < G(I) \le I$ for $I > 0$, $G'(0) = 1$, and $G(x)/x$ Lipschitz on $[0, A/\mu_1]$ ($G$ need not be monotone, allowing behavioural saturation). For every positive initial value there is a unique global solution that stays in $\mathbb R^3_+$ almost surely.

**Thresholds.** Let

$$R_0 = \frac{\beta A}{\mu_1(\mu_2 + \delta)}, \qquad R_0^S = R_0 - \frac{A^2\sigma^2}{2\mu_1^2(\mu_2 + \delta)} .$$

**Theorem.** If either (C1) $R_0^S < 1$ and $\sigma^2 < \beta\mu_1/A$, or (C2) $\sigma^2 > \dfrac{\beta^2}{2(\mu_2 + \delta)} = \dfrac{\beta\mu_1}{A}\cdot\dfrac{R_0}{2}$, then almost surely

$$\lim_{t\to\infty} S(t) = \frac{A}{\mu_1}, \qquad \lim_{t\to\infty} I(t) = 0, \qquad \lim_{t\to\infty} R(t) = 0,$$

and $I(t) \to 0$ exponentially fast.

## Remarks

The source's claims beyond the statement above. Large environmental noise may help bring about extinction: since $R_0^S < R_0$, noise can eliminate an infection that the deterministic model predicts to be endemic (Remark 2 and Eq. (7)).

## Sources

- D. Li, J. Cui, M. Liu, S. Liu, "The Evolutionary Dynamics of Stochastic Epidemic Model with Nonlinear Incidence Rate", Bulletin of Mathematical Biology 77 (2015) 1705–1743, Section 2 (model Eqs. 1–3, assumptions (H1)–(H3), Lemmas 1–2), Section 3 (conditions (C1)–(C2), $R_0^S$ Eq. 7, Theorem 1 and the remark after it on exponential convergence, Remark 2), <https://doi.org/10.1007/s11538-015-0101-9> (PMC7088780).
