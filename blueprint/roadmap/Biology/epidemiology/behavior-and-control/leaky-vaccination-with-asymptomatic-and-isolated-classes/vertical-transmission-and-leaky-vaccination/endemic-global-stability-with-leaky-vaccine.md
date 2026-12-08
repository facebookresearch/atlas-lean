# Endemic global stability with leaky vaccine

This page asks when the equilibrium at which the infection persists attracts all solutions of an epidemic model with a leaky vaccine, in the case without vertical transmission and without vaccination of exposed individuals.

**Model.** Population fractions $S, V, E, I, L, R$ (susceptible, vaccinated, exposed, severe infectious, mild infectious, recovered) with equal birth and death rate $\mu$ evolve as

$$\begin{aligned}
\dot S &= \mu - \rho\mu E - \beta S(I + L) + \lambda V - (\varepsilon + \mu)S, &
\dot V &= \varepsilon S + \varepsilon_1 E - \lambda V - \kappa\beta V(I + L) - \mu V,\\
\dot E &= \beta S(I + L) + \kappa\beta V(I + L) + \rho\mu E - (\alpha + \varepsilon_1 + \mu)E, &
\dot I &= \alpha\gamma E - (\delta_1 + \mu) I,\\
\dot L &= \alpha(1 - \gamma) E - (\delta_2 + \mu) L, &
\dot R &= \delta_1 I + \delta_2 L - \mu R,
\end{aligned}$$

where $\beta$ is the transmission rate, a fraction $\rho \in [0,1]$ of the offspring of exposed parents is born exposed (vertical transmission), $\varepsilon$ and $\varepsilon_1$ are vaccination rates of susceptible and exposed individuals, $\lambda$ is waning of vaccine protection, $\kappa \in [0,1]$ is the relative susceptibility of vaccinated individuals (leaky vaccine), $\alpha$ the progression rate, $\gamma$ the severe fraction and $\delta_1, \delta_2$ recovery rates. An endemic equilibrium is an equilibrium of the model at which $S, V, E, I, L$ are all positive.

The basic reproduction number is $R_0 = R_E + R_I + R_L$, where

$$R_E = \frac{\rho\mu}{\alpha + \varepsilon_1 + \mu},\quad R_I = \frac{\beta\alpha\gamma(\lambda + \mu + \kappa\varepsilon)}{(\alpha + \varepsilon_1 + \mu)(\varepsilon + \lambda + \mu)(\delta_1 + \mu)},\quad R_L = \frac{\beta\alpha(1 - \gamma)(\lambda + \mu + \kappa\varepsilon)}{(\alpha + \varepsilon_1 + \mu)(\varepsilon + \lambda + \mu)(\delta_2 + \mu)}.$$

**Theorem.** For $R_0 > 1$ the unique endemic equilibrium is globally stable when $\rho = \varepsilon_1 = 0$, $\varepsilon > 0$ and $0 < \gamma < 1$.

## Depends on

- [R0 with vertical transmission and leaky vaccine](r0-with-vertical-transmission-and-leaky-vaccine.md)
- [Unique endemic equilibrium with leaky vaccine](unique-endemic-equilibrium-with-leaky-vaccine.md)

## Proof depends on

None.

## Remarks

The source's Theorem 3 states only $\rho = \varepsilon_1 = 0$ (Section 3) and leaves $\varepsilon > 0$ and $0 < \gamma < 1$ implicit: its proofs take "all of the parameters are positive" (Appendix B, proof of Theorem 2), and the proof of Theorem 3 uses $V/V^*$, $I/I^*$, $L/L^*$ and divides by $\alpha\gamma$ and $\alpha(1-\gamma)$ (Appendix B, the change of variables before (A10) and the Lyapunov function after it).

## Sources

- Y. Li, X. Liu and L. Wang, "Modelling the transmission dynamics and control of mumps in mainland China", International Journal of Environmental Research and Public Health 15 (2018), 33, Theorem 3, <https://doi.org/10.3390/ijerph15010033>, PMCID: PMC5800133.
