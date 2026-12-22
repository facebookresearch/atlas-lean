# Effective reproduction ratio under time-varying contact and diagnosis rates

Consider a closed population split into susceptibles $S$, exposed $E$, symptomatic infectives $I$, asymptomatic infectives $A$, quarantined susceptibles $S_q$, quarantined exposed $E_q$, hospitalized (isolated) cases $H$ and recovered $R$, evolving by

$$\begin{aligned}
S' &= -\bigl(\beta c(t) + c(t) q (1-\beta)\bigr) S (I + \theta A) + \lambda S_q, \\
E' &= \beta c(t) (1-q) S (I + \theta A) - \sigma E, \\
I' &= \sigma \varrho E - \bigl(\delta_I(t) + \alpha + \gamma_I\bigr) I, \\
A' &= \sigma (1-\varrho) E - \gamma_A A, \\
S_q' &= (1-\beta) c(t) q S (I + \theta A) - \lambda S_q, \\
E_q' &= \beta c(t) q S (I + \theta A) - \delta_q E_q, \\
H' &= \delta_I(t) I + \delta_q E_q - (\alpha + \gamma_H) H, \\
R' &= \gamma_I I + \gamma_A A + \gamma_H H,
\end{aligned}$$

where $c(t) \ge 0$ is the contact rate and $\delta_I(t) > 0$ is the diagnosis (isolation) rate of symptomatic cases for every $t \ge 0$, $\beta \in [0,1]$ the transmission probability per contact, $q \in [0,1)$ the fraction of contacts traced and quarantined, $\theta \ge 0$ the relative infectiousness of asymptomatic cases, $\varrho \in [0,1]$ the probability that an exposed individual becomes symptomatic, $\sigma > 0$ the rate of leaving latency, $\alpha \ge 0$ the disease-induced death rate, $\gamma_I, \gamma_A > 0$ recovery rates, and $S_0 \ge 0$ the susceptible population at the disease-free state (in the source's special intervention model, $c(t) = (c_0 - c_b) e^{-r_1 t} + c_b$ and $1/\delta_I(t) = (1/\delta_{I0} - 1/\delta_{If}) e^{-r_2 t} + 1/\delta_{If}$ with $c_b < c_0$ and $\delta_{If} > \delta_{I0}$, which is not assumed as a hypothesis here). The effective daily reproduction ratio is

$$R_d(t) = \left[\frac{\beta \varrho c(t) (1-q)}{\delta_I(t) + \alpha + \gamma_I} + \frac{\beta c(t) \theta (1-\varrho)(1-q)}{\gamma_A}\right] S_0 .$$

For every $t \ge 0$, $R_d(t)$ equals the spectral radius of the next-generation matrix of the transmitting subsystem $(E, I, A)$ with $c(t)$ and $\delta_I(t)$ frozen at time $t$, and $R_d(t) < 1$ holds if and only if the frozen linearization $F - V$ is Hurwitz.

## Sources

- Tang B, Bragazzi NL, Li Q, Tang S, Xiao Y, Wu J. An updated estimation of the risk of transmission of the novel coronavirus (2019-nCov). *Infectious Disease Modelling* (2020), Methods, "Time-dependent dynamic model". DOI <https://doi.org/10.1016/j.idm.2020.02.001>. PMCID PMC7029158.
