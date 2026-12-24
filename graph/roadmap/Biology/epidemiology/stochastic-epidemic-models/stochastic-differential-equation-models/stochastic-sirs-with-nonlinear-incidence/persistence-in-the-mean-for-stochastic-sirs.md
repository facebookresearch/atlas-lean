# Persistence in the mean for stochastic SIRS

This page concerns a stochastic SIRS epidemic model with recruitment, unequal mortalities, a general nonlinear incidence $\beta S G(I)$ and Gaussian white noise in the transmission rate. It asks when the infection, and the other compartments, keep a positive long-run time average almost surely.

**Model.** With recruitment $A > 0$, mortalities $\mu_1 \le \min\{\mu_2, \mu_3\}$ of susceptible, infectious and recovered individuals, recovery rate $\delta$, loss of immunity rate $\lambda$, and transmission rate perturbed as $\beta \mapsto \beta + \sigma\,\xi(t)$ with Gaussian white noise $\xi$ of intensity $\sigma > 0$, the Itô system is

$$\begin{aligned}
dS &= \big(A - \mu_1 S + \lambda R - \beta S G(I)\big)dt - \sigma S G(I)\,dB(t), \\
dI &= \big(\beta S G(I) - (\mu_2 + \delta) I\big)dt + \sigma S G(I)\,dB(t), \\
dR &= \big(\delta I - (\mu_3 + \lambda) R\big)dt,
\end{aligned}$$

where $B$ is a standard Brownian motion and the incidence function satisfies $G(0) = 0$, $0 < G(I) \le I$ for $I > 0$, $G'(0) = 1$, and $G(x)/x$ Lipschitz on $[0, A/\mu_1]$ ($G$ need not be monotone, allowing behavioural saturation). For every positive initial value there is a unique global solution that stays in $\mathbb R^3_+$ almost surely.

**Thresholds.** Let

$$R_0 = \frac{\beta A}{\mu_1(\mu_2 + \delta)}, \qquad R_0^S = R_0 - \frac{A^2\sigma^2}{2\mu_1^2(\mu_2 + \delta)} ,$$

and let $\Psi(x) = -\tfrac12\sigma^2x^2 + \beta x - (\mu_2 + \delta)$.

**Theorem.** If $R_0^S > 1$, the infection persists in the time mean: $\liminf_{t\to\infty}\frac1t\int_0^t I(s)\,ds > 0$ almost surely (with an explicit lower bound proportional to $\Psi(A/\mu_1)$), and similar positive lower bounds hold for the time means of $S$ and $R$.

## Remarks

The source's claims beyond the statement above. If $R_0^S > 1$, the solution from any positive initial value in $\Gamma = \{x \in (0,A/\mu_1)^3 : x_1+x_2+x_3 \le A/\mu_1\}$ is positive recurrent with a unique ergodic stationary distribution in $\Gamma$ (Theorem 3, Section 4).

## Sources

- D. Li, J. Cui, M. Liu, S. Liu, "The Evolutionary Dynamics of Stochastic Epidemic Model with Nonlinear Incidence Rate", Bulletin of Mathematical Biology 77 (2015) 1705–1743, Section 2 (model Eqs. 1–3, assumptions (H1)–(H3), Lemmas 1–2), Section 3 ($R_0^S$ Eq. 7) and Section 4 (Theorem 2 (i)–(iii), Theorem 3), <https://doi.org/10.1007/s11538-015-0101-9> (PMC7088780).
