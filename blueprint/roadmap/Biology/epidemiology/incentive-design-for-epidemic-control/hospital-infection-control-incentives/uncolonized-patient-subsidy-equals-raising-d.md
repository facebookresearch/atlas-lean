# Uncolonized-patient subsidy equals raising D

This page asks how a subsidy paid for each uncolonized patient at equilibrium changes the cost a hospital minimizes when choosing its infection-control spending.

**Model.** Let $X(t) \in [0, 1]$ be the fraction of a hospital's patients colonized by a pathogen. Patients are discharged at rate $\sigma$ (mean stay $1/\sigma$), a fraction $\kappa \in [0, 1)$ of admissions is already colonized, colonization clears at rate $\lambda$, and transmission occurs at rate $\beta(c)$, where $c \ge 0$ is the total investment in infection control:

$$\frac{dX}{dt} = \sigma(\kappa - X) + \beta(c)\, X (1 - X) - \lambda X, \qquad \beta(c) = \frac{a}{1 + b \sqrt{c}}\quad (a, b > 0).$$

Let $\bar X(c)$ be the equilibrium fraction colonized at investment $c$, $h \ge 0$ the hospital's own spending, and $D > 0$ the cost per colonized patient, so that without a subsidy ($c = h$) the hospital minimizes $h + D \bar X$. Under a subsidy $s$ paid for each uncolonized patient at equilibrium, the total investment is still $c = h$, and the hospital's total cost is $h + D \bar X - s(1 - \bar X)$.

**Proposition.** A subsidy paid per uncolonized patient is equivalent to raising $D$, the cost per colonized patient.

## Sources

- S. E. Drohan, S. A. Levin, B. T. Grenfell, R. Laxminarayan, "Incentivizing hospital infection control", Proceedings of the National Academy of Sciences of the USA 116 (2019) 6221–6225, Single-Hospital Game, "Subsidies" (subsidy for each uninfected patient), <https://doi.org/10.1073/pnas.1812231116> (PMC6442548).
