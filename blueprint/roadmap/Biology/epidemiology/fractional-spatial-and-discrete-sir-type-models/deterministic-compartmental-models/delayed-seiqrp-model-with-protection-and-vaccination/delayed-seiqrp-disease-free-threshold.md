# Delayed SEIQRP disease-free threshold

This page concerns the delayed SEIQRP epidemic model in population proportions, where a delay models the incubation of the infection process. It asks how the stability of the disease-free equilibrium depends on the basic reproduction number $R_0$, for every value of the delay.

**Model.** In proportions of a population with equal birth and death rate $b$, let $s, e, i, q, r, p$ be susceptible, exposed, infectious, quarantined, recovered and protected (insusceptible) fractions, with incubation of the infection process modelled by a delay $\tau \ge 0$:

$$\begin{aligned}
\dot s &= b - \beta s(t-\tau)i(t-\tau) - (\alpha + b)s, & \dot e &= \beta s(t-\tau)i(t-\tau) - (\gamma + b)e,\\
\dot i &= \gamma e - (\delta + b)i, & \dot q &= \delta i - (\lambda + b)q,\\
\dot r &= \lambda q - br, & \dot p &= \alpha s - bp,
\end{aligned}$$

with $\beta$ transmission, $\alpha$ protection, $\gamma$ progression, $\delta$ quarantine and $\lambda$ recovery rates, all positive. The disease-free equilibrium is $\Sigma_0 = (\tfrac{b}{\alpha+b}, 0,0,0,0, \tfrac{\alpha}{\alpha+b})$, and

$$R_0 = \frac{\beta\gamma b}{(\alpha+b)(\delta+b)(\gamma+b)} .$$

**Theorem.** If $R_0 < 1$, $\Sigma_0$ is locally asymptotically stable for every delay $\tau \ge 0$; if $R_0 > 1$, it is unstable for every $\tau \ge 0$.

## Proof sketch

Only the $(s,e,i)$ block matters for stability, since $q, r, p$ are driven linearly. At $\Sigma_0$, whose $s$-component is $s_0 = b/(\alpha+b)$, the delayed term enters only through $\beta s_0 i(t-\tau)$, and the characteristic equation in the variable $y$ reduces to $(y + \gamma + b)(y + \delta + b) = \beta\gamma s_0 e^{-\tau y}$. For $R_0 < 1$, Rouché's theorem shows that no root crosses the imaginary axis as $\tau$ grows, while for $R_0 > 1$ there is a positive real root for every $\tau$.

## Sources

- Mohamed A. Zaitri, Cristiana J. Silva and Delfim F. M. Torres, "Stability Analysis of Delayed COVID-19 Models", *Axioms* 11 (2022), 400, <https://doi.org/10.3390/axioms11080400>. Preprint version: arXiv:2208.06649 (2022), Section 2.2, Theorem 1 (stability of the disease free equilibrium of the normalized seiqrp delayed model), <https://doi.org/10.48550/arXiv.2208.06649>.
