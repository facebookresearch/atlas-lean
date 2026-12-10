# Hospital optimal spending first-order condition

This page asks what condition characterizes a hospital's cost-minimizing infection-control spending when it pays its own control costs plus a fixed cost for each colonized patient at equilibrium.

**Model.** Let $X(t) \in [0, 1]$ be the fraction of a hospital's patients colonized by a pathogen. Patients are discharged at rate $\sigma$ (mean stay $1/\sigma$), a fraction $\kappa \in [0, 1)$ of admissions is already colonized, colonization clears at rate $\lambda$, and transmission occurs at rate $\beta(c)$, where $c \ge 0$ is the total investment in infection control:

$$\frac{dX}{dt} = \sigma(\kappa - X) + \beta(c)\, X (1 - X) - \lambda X, \qquad \beta(c) = \frac{a}{1 + b \sqrt{c}}\quad (a, b > 0).$$

Let $\mathcal{R}_0(c) = \beta(c)/(\sigma + \lambda)$, and let $\bar X(c)$ be the stable equilibrium fraction colonized at investment $c$: for $\kappa > 0$ the unique equilibrium in $(0, 1)$, and for $\kappa = 0$ the value $\max(0, 1 - 1/\mathcal{R}_0(c))$. The hospital's own spending on infection control is $h \ge 0$, and $D > 0$ is the excess cost per colonized patient at equilibrium.

**Proposition.** If stays are short enough that $X$ is near equilibrium, a hospital spending $h$ (with $c = h$) and paying $D$ per colonized patient minimizes $h + D \bar X(h)$; an interior optimum $h > 0$ at which $\bar X$ is differentiable satisfies
$$1 + D \frac{d\bar X}{dh} = 0 .$$
The condition does not cover an optimum at the spending that just eliminates the pathogen when $\kappa = 0$, where $\bar X$ is not differentiable.

## Sources

- S. E. Drohan, S. A. Levin, B. T. Grenfell, R. Laxminarayan, "Incentivizing hospital infection control", Proceedings of the National Academy of Sciences of the USA 116 (2019) 6221–6225, Single-Hospital Game, "Equilibrium analysis and optimization", <https://doi.org/10.1073/pnas.1812231116> (PMC6442548).
