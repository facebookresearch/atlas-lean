# Matching subsidy raises return per dollar

This page asks how a dollar-for-dollar matching subsidy, which adds public money in proportion to the hospital's own spending, changes the transmission rate and equilibrium colonization that a given amount of hospital spending buys.

**Model.** Let $X(t) \in [0, 1]$ be the fraction of a hospital's patients colonized by a pathogen. Patients are discharged at rate $\sigma$ (mean stay $1/\sigma$), a fraction $\kappa \in [0, 1)$ of admissions is already colonized, colonization clears at rate $\lambda$, and transmission occurs at rate $\beta(c)$, where $c \ge 0$ is the total investment in infection control:

$$\frac{dX}{dt} = \sigma(\kappa - X) + \beta(c)\, X (1 - X) - \lambda X, \qquad \beta(c) = \frac{a}{1 + b \sqrt{c}}\quad (a, b > 0).$$

The function $\beta$ is strictly decreasing in $c$. Let $\mathcal{R}_0(c) = \beta(c)/(\sigma + \lambda)$, and let $\bar X(c)$ be the stable equilibrium fraction colonized at investment $c$: for $\kappa > 0$ the unique equilibrium in $(0, 1)$, and for $\kappa = 0$ the value $\max(0, 1 - 1/\mathcal{R}_0(c))$. Let $h \ge 0$ be the hospital's own spending. Under a matching subsidy, the policymaker adds $s_m > 0$ dollars of infection control for every dollar the hospital spends, so the total investment is $c = h(1 + s_m)$ and the policymaker's cost is $s = s_m h$. The return on the hospital's spending $h$ is the transmission rate and the equilibrium colonization that this spending buys.

**Proposition.** In this model, a matching subsidy raises the return on each dollar the hospital spends, in this sense: for all $h > 0$ and $s_m > 0$, $\beta(h(1 + s_m)) < \beta(h)$, so at the same hospital spending $h$ the equilibrium colonized fraction $\bar X(h(1 + s_m))$ is at most $\bar X(h)$, and strictly less when $\kappa > 0$.

This is an elementary consequence of the source's model and its definition of the matching subsidy, not a result the source states as a theorem.

## Sources

- S. E. Drohan, S. A. Levin, B. T. Grenfell, R. Laxminarayan, "Incentivizing hospital infection control", Proceedings of the National Academy of Sciences of the USA 116 (2019) 6221–6225, Single-Hospital Game, "Subsidies" (definition of the dollar-for-dollar matching subsidy, $c = h(1 + s_m)$), <https://doi.org/10.1073/pnas.1812231116> (PMC6442548).
