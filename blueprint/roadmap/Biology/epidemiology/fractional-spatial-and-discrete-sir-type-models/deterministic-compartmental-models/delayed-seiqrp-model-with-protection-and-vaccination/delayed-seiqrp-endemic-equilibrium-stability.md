# Delayed SEIQRP endemic equilibrium stability

This page concerns the delayed SEIQRP epidemic model in population proportions, where a delay models the incubation of the infection process. It asks under which conditions on the basic reproduction number $R_0$ the endemic equilibrium is locally asymptotically stable, without and with delay.

**Model.** In proportions of a population with equal birth and death rate $b$, let $s, e, i, q, r, p$ be susceptible, exposed, infectious, quarantined, recovered and protected (insusceptible) fractions, with incubation of the infection process modelled by a delay $\tau \ge 0$:

$$\begin{aligned}
\dot s &= b - \beta s(t-\tau)i(t-\tau) - (\alpha + b)s, & \dot e &= \beta s(t-\tau)i(t-\tau) - (\gamma + b)e,\\
\dot i &= \gamma e - (\delta + b)i, & \dot q &= \delta i - (\lambda + b)q,\\
\dot r &= \lambda q - br, & \dot p &= \alpha s - bp,
\end{aligned}$$

with $\beta$ transmission, $\alpha$ protection, $\gamma$ progression, $\delta$ quarantine and $\lambda$ recovery rates, all positive. The basic reproduction number is

$$R_0 = \frac{\beta\gamma b}{(\alpha+b)(\delta+b)(\gamma+b)} .$$

The endemic equilibrium is $\Sigma^+ = (s^+, e^+, i^+, q^+, r^+, p^+)$, with $s^+ = (\delta+b)(\gamma+b)/(\beta\gamma)$ and

$$i^+ = \frac{\beta\gamma b - (\delta+b)(\gamma+b)(\alpha+b)}{\beta(\delta+b)(\gamma+b)},\quad e^+ = \frac{\beta s^+ i^+}{\gamma+b},\quad q^+ = \frac{\delta i^+}{\lambda+b},\quad r^+ = \frac{\lambda q^+}{b},\quad p^+ = \frac{\alpha s^+}{b}.$$

Let $M_1 = -(\alpha+b)^2[(\delta+b)^2 + (\gamma+b)^2]$, $M_2 = 2(\alpha+b)^2[(\delta+\gamma+2b)^2 - 3(\delta+b)(\gamma+b)] + 2(\alpha+b)(\delta+b)(\gamma+b)(\delta+\gamma+2b)$ and $M_3 = 2(\alpha+b)(\delta+b)(\gamma+b)(\alpha - \delta - \gamma - b)$.

**Theorem.** For $\tau = 0$ and $R_0 > 1$ the endemic equilibrium $\Sigma^+$ is locally asymptotically stable. For $\tau > 0$ it remains locally asymptotically stable provided

$$1 < R_0 < \min\Big(3,\ 1 + \frac{\sqrt{(\alpha+b)^2 + (\delta+b)^2 + (\gamma+b)^2}}{\alpha+b}\Big) \quad\text{and}\quad M_1R_0^2 + M_2R_0 + M_3 > 0.$$

## Proof sketch

Only the $(s,e,i)$ block matters for stability, since $q, r, p$ are driven linearly. At $\Sigma^+$, the conditions on $R_0$ exclude purely imaginary roots $y = i\omega$ of the delayed characteristic polynomial for all real $\omega$, so stability at $\tau = 0$ persists for all delays.

## Sources

- Mohamed A. Zaitri, Cristiana J. Silva and Delfim F. M. Torres, "Stability Analysis of Delayed COVID-19 Models", *Axioms* 11 (2022), 400, <https://doi.org/10.3390/axioms11080400>. Preprint version: arXiv:2208.06649 (2022), Section 2.2, Theorem 2 (stability of the endemic equilibrium point of the normalized seiqrp delayed model), <https://doi.org/10.48550/arXiv.2208.06649>.
