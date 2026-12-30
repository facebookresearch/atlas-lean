# Vaccinated SEIQRPW disease-free threshold

This page concerns the delayed SEIQRP epidemic model in population proportions with an added vaccinated class. It asks how the stability of the disease-free equilibrium depends on the basic reproduction number with vaccination, $\tilde R_0$, for every value of the delay.

**Model.** In proportions of a population with equal birth and death rate $b$, let $s, e, i, q, r, p$ be susceptible, exposed, infectious, quarantined, recovered and protected (insusceptible) fractions, with incubation of the infection process modelled by a delay $\tau \ge 0$. Adding a vaccinated class $w$, with $\dot s$ losing $us$ and $\dot w = us - bw$ ($u$ the vaccination rate), gives

$$\begin{aligned}
\dot s &= b - \beta s(t-\tau)i(t-\tau) - (\alpha + u + b)s, & \dot e &= \beta s(t-\tau)i(t-\tau) - (\gamma + b)e,\\
\dot i &= \gamma e - (\delta + b)i, & \dot q &= \delta i - (\lambda + b)q,\\
\dot r &= \lambda q - br, & \dot p &= \alpha s - bp,\\
\dot w &= us - bw, & &
\end{aligned}$$

with $\beta$ transmission, $\alpha$ protection, $\gamma$ progression, $\delta$ quarantine and $\lambda$ recovery rates, all positive. The disease-free equilibrium of this model is $\Sigma_1 = (\tfrac{b}{\alpha+u+b}, 0,0,0,0, \tfrac{\alpha}{\alpha+u+b}, \tfrac{u}{\alpha+u+b})$, and its basic reproduction number is

$$\tilde R_0 = \frac{\beta\gamma b}{(\alpha + u + b)(\delta+b)(\gamma+b)},$$

which for $u = 0$ is the basic reproduction number $R_0 = \beta\gamma b/((\alpha+b)(\delta+b)(\gamma+b))$ of the model without vaccination.

**Theorem.** For this model the same delay-independent dichotomy holds for the disease-free equilibrium with $\tilde R_0$ in place of $R_0$: if $\tilde R_0 < 1$, $\Sigma_1$ is locally asymptotically stable for every delay $\tau \ge 0$; if $\tilde R_0 > 1$, it is unstable for every $\tau \ge 0$.

## Sources

- Mohamed A. Zaitri, Cristiana J. Silva and Delfim F. M. Torres, "Stability Analysis of Delayed COVID-19 Models", *Axioms* 11 (2022), 400, <https://doi.org/10.3390/axioms11080400>. Preprint version: arXiv:2208.06649 (2022), Sections 2–3 (normalized SEIQRP model, equilibria, $R_0$), Section 3.3, Theorem 3 (stability of the disease free equilibrium of the normalized seiqrpw delayed model with vaccination), <https://doi.org/10.48550/arXiv.2208.06649>.
