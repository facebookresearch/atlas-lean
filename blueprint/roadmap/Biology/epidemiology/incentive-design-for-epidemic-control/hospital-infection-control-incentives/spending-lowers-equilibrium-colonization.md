# Spending lowers equilibrium colonization

This page asks how the equilibrium fraction of colonized patients in a chemostat model of one hospital responds to the total investment in infection control.

**Model.** Let $X(t) \in [0, 1]$ be the fraction of a hospital's patients colonized by a pathogen. Patients are discharged at rate $\sigma$ (mean stay $1/\sigma$), a fraction $\kappa \in [0, 1)$ of admissions is already colonized, colonization clears at rate $\lambda$, and transmission occurs at rate $\beta(c)$, where $c \ge 0$ is the total investment in infection control:

$$\frac{dX}{dt} = \sigma(\kappa - X) + \beta(c)\, X (1 - X) - \lambda X, \qquad \beta(c) = \frac{a}{1 + b \sqrt{c}}\quad (a, b > 0).$$

The transmission rate $\beta(c)$ decreases in $c$ with diminishing returns: each further dollar of investment lowers $\beta$ by less than the dollar before it. Write $\beta$ for $\beta(c)$, $F(X) = -\beta X^2 + (\beta - \sigma - \lambda) X + \sigma\kappa$ for the right-hand side, and $\mathcal{R}_0(c) = \beta(c)/(\sigma + \lambda)$ for the basic reproduction number. The equilibrium colonization $\bar X$ is the stable equilibrium of the model:

- if $\kappa > 0$, it is the unique equilibrium in $(0, 1)$,

    $$\bar X = \frac{(\beta - \sigma - \lambda) + \sqrt{(\beta - \sigma - \lambda)^2 + 4\beta\sigma\kappa}}{2\beta};$$

- if $\kappa = 0$, it is $\bar X = 1 - 1/\mathcal{R}_0$ when $\mathcal{R}_0 > 1$, and $\bar X = 0$ when $\mathcal{R}_0 \le 1$.

**Proposition.** In both cases $\bar X$ is non-increasing in $c$, so infection-control spending lowers equilibrium colonization with diminishing returns.

## Expansion

Monotonicity in $c$ follows because $\partial F / \partial \beta = X(1 - X) > 0$ and $\beta$ decreases in $c$, so the root moves down.

## Sources

- S. E. Drohan, S. A. Levin, B. T. Grenfell, R. Laxminarayan, "Incentivizing hospital infection control", Proceedings of the National Academy of Sciences of the USA 116 (2019) 6221–6225, Single-Hospital Game (form of $\beta(c)$) and "Equilibrium analysis and optimization", <https://doi.org/10.1073/pnas.1812231116> (PMC6442548).
