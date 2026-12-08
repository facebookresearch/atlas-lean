# Disease-free global stability with leaky vaccine

This page asks when every solution of an epidemic model with vertical transmission and a leaky vaccine goes to its disease-free equilibrium.

**Model.** Population fractions $S, V, E, I, L, R$ (susceptible, vaccinated, exposed, severe infectious, mild infectious, recovered) with equal birth and death rate $\mu$ evolve as

$$\begin{aligned}
\dot S &= \mu - \rho\mu E - \beta S(I + L) + \lambda V - (\varepsilon + \mu)S, &
\dot V &= \varepsilon S + \varepsilon_1 E - \lambda V - \kappa\beta V(I + L) - \mu V,\\
\dot E &= \beta S(I + L) + \kappa\beta V(I + L) + \rho\mu E - (\alpha + \varepsilon_1 + \mu)E, &
\dot I &= \alpha\gamma E - (\delta_1 + \mu) I,\\
\dot L &= \alpha(1 - \gamma) E - (\delta_2 + \mu) L, &
\dot R &= \delta_1 I + \delta_2 L - \mu R,
\end{aligned}$$

where $\beta$ is the transmission rate, a fraction $\rho \in [0,1]$ of the offspring of exposed parents is born exposed (vertical transmission), $\varepsilon$ and $\varepsilon_1$ are vaccination rates of susceptible and exposed individuals, $\lambda$ is waning of vaccine protection, $\kappa \in [0,1]$ is the relative susceptibility of vaccinated individuals (leaky vaccine), $\alpha$ the progression rate, $\gamma$ the severe fraction and $\delta_1, \delta_2$ recovery rates. The disease-free equilibrium is $S_0 = (\lambda + \mu)/(\varepsilon + \lambda + \mu)$, $V_0 = \varepsilon/(\varepsilon + \lambda + \mu)$, $E = I = L = R = 0$. The simplex is the set of non-negative fractions $(S, V, E, I, L, R)$ with $S + V + E + I + L + R = 1$.

The basic reproduction number is $R_0 = R_E + R_I + R_L$, where

$$R_E = \frac{\rho\mu}{\alpha + \varepsilon_1 + \mu},\quad R_I = \frac{\beta\alpha\gamma(\lambda + \mu + \kappa\varepsilon)}{(\alpha + \varepsilon_1 + \mu)(\varepsilon + \lambda + \mu)(\delta_1 + \mu)},\quad R_L = \frac{\beta\alpha(1 - \gamma)(\lambda + \mu + \kappa\varepsilon)}{(\alpha + \varepsilon_1 + \mu)(\varepsilon + \lambda + \mu)(\delta_2 + \mu)}.$$

**Theorem.** The disease-free equilibrium is globally asymptotically stable in the simplex for $R_0 \le 1$.

## Depends on

- [R0 with vertical transmission and leaky vaccine](r0-with-vertical-transmission-and-leaky-vaccine.md)

## Proof depends on

None.

## Sources

- Y. Li, X. Liu and L. Wang, "Modelling the transmission dynamics and control of mumps in mainland China", International Journal of Environmental Research and Public Health 15 (2018), 33, Theorem 2, <https://doi.org/10.3390/ijerph15010033>, PMCID: PMC5800133.
