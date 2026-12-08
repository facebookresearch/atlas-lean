# Fixed subsidy crowds out hospital spending

This page asks how a hospital's own infection-control spending responds when a policymaker gives it a fixed amount of money to spend on infection control.

**Model.** Let $X(t) \in [0, 1]$ be the fraction of a hospital's patients colonized by a pathogen. Patients are discharged at rate $\sigma$ (mean stay $1/\sigma$), a fraction $\kappa \in [0, 1)$ of admissions is already colonized, colonization clears at rate $\lambda$, and transmission occurs at rate $\beta(c)$, where $c \ge 0$ is the total investment in infection control:

$$\frac{dX}{dt} = \sigma(\kappa - X) + \beta(c)\, X (1 - X) - \lambda X, \qquad \beta(c) = \frac{a}{1 + b \sqrt{c}}\quad (a, b > 0).$$

Let $\bar X(c)$ be the equilibrium fraction colonized at investment $c$, $h \ge 0$ the hospital's own spending, and $D > 0$ the cost per colonized patient. Without a subsidy ($c = h$) the hospital minimizes $h + D \bar X$; let $c^\ast$ be the minimizing total investment, and let $h^\ast$ be the hospital's optimal own spending under the subsidy.

**Proposition.** Under a fixed subsidy $s$ (so $c = h + s$, while the hospital's own cost is still $h + D\bar X$), the optimal total investment $c^\ast$ is unchanged and the hospital's own spending falls one for one, $h^\ast = c^\ast - s$, while $c^\ast - s \ge 0$: the subsidy crowds out private spending.

## Expansion

The crowding-out result holds because the hospital's objective depends on $h$ only through $c = h + s$ apart from the linear term $h = c - s$, so the minimizing $c$ does not depend on $s$.

## Sources

- S. E. Drohan, S. A. Levin, B. T. Grenfell, R. Laxminarayan, "Incentivizing hospital infection control", Proceedings of the National Academy of Sciences of the USA 116 (2019) 6221–6225, Single-Hospital Game, "Subsidies" (fixed subsidy), <https://doi.org/10.1073/pnas.1812231116> (PMC6442548).
