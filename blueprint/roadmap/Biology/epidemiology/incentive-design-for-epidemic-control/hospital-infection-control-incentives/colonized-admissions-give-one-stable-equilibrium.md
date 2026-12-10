# Colonized admissions give one stable equilibrium

This page concerns the equilibria of a chemostat model of pathogen colonization in one hospital when some admitted patients are already colonized, and whether the equilibrium the dynamics settle at is unique and attracting.

**Model.** Let $X(t) \in [0, 1]$ be the fraction of a hospital's patients colonized by a pathogen. Patients are discharged at rate $\sigma$ (mean stay $1/\sigma$), a fraction $\kappa \in [0, 1)$ of admissions is already colonized, colonization clears at rate $\lambda$, and transmission occurs at rate $\beta(c)$, where $c \ge 0$ is the total investment in infection control:

$$\frac{dX}{dt} = \sigma(\kappa - X) + \beta(c)\, X (1 - X) - \lambda X, \qquad \beta(c) = \frac{a}{1 + b \sqrt{c}}\quad (a, b > 0).$$

Write $\beta$ for $\beta(c)$ at a fixed investment $c$, and $F(X) = -\beta X^2 + (\beta - \sigma - \lambda) X + \sigma\kappa$ for the right-hand side.

**Theorem.** If $\kappa > 0$, the right-hand side is a downward quadratic in $X$ that is positive at $X = 0$, so there is exactly one equilibrium in $(0, 1)$,
$$\bar X = \frac{(\beta - \sigma - \lambda) + \sqrt{(\beta - \sigma - \lambda)^2 + 4\beta\sigma\kappa}}{2\beta},$$
and it is globally attracting on $[0, 1]$.

## Expansion

For $\kappa > 0$, the function $F(X) = -\beta X^2 + (\beta - \sigma - \lambda) X + \sigma\kappa$ has $F(0) = \sigma\kappa > 0$ and $F(1) = -\lambda - \sigma(1 - \kappa) < 0$, so it has one root in $(0, 1)$ and the other negative; $F > 0$ below and $F < 0$ above the root gives global stability on $[0, 1]$.

## Sources

- S. E. Drohan, S. A. Levin, B. T. Grenfell, R. Laxminarayan, "Incentivizing hospital infection control", Proceedings of the National Academy of Sciences of the USA 116 (2019) 6221–6225, Single-Hospital Game, "Equilibrium analysis and optimization", <https://doi.org/10.1073/pnas.1812231116> (PMC6442548).
