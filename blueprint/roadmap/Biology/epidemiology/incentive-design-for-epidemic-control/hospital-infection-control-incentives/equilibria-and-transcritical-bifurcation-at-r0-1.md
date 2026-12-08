# Equilibria and transcritical bifurcation at R0 = 1

This page concerns a chemostat model of pathogen colonization in one hospital when no admitted patient is already colonized. It asks which equilibria exist, which are stable, and how this changes as the basic reproduction number crosses one.

**Model.** Let $X(t) \in [0, 1]$ be the fraction of a hospital's patients colonized by a pathogen. Patients are discharged at rate $\sigma$ (mean stay $1/\sigma$), a fraction $\kappa \in [0, 1)$ of admissions is already colonized, colonization clears at rate $\lambda$, and transmission occurs at rate $\beta(c)$, where $c \ge 0$ is the total investment in infection control:

$$\frac{dX}{dt} = \sigma(\kappa - X) + \beta(c)\, X (1 - X) - \lambda X, \qquad \beta(c) = \frac{a}{1 + b \sqrt{c}}\quad (a, b > 0).$$

Write $\beta$ for $\beta(c)$ at a fixed investment $c$, and let $\mathcal{R}_0 = \mathcal{R}_0(c) = \beta(c)/(\sigma + \lambda)$ be the basic reproduction number. An equilibrium is feasible when it lies in $[0, 1]$.

**Theorem.** If $\kappa = 0$, the equilibria are $X = 0$ and $\bar X = 1 - 1/\mathcal{R}_0$; for $\mathcal{R}_0 > 1$ the positive one is stable and $X = 0$ unstable, for $\mathcal{R}_0 < 1$ only $X = 0$ is feasible, and the system has a transcritical bifurcation at $\mathcal{R}_0 = 1$.

## Expansion

For $\kappa = 0$ the model is logistic with intrinsic rate $\beta - \sigma - \lambda$.

## Sources

- S. E. Drohan, S. A. Levin, B. T. Grenfell, R. Laxminarayan, "Incentivizing hospital infection control", Proceedings of the National Academy of Sciences of the USA 116 (2019) 6221–6225, Single-Hospital Game, "Equilibrium analysis and optimization" (case $\kappa = 0$), <https://doi.org/10.1073/pnas.1812231116> (PMC6442548).
