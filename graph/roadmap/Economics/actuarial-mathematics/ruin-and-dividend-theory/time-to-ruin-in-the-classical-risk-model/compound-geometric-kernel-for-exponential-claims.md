# Compound geometric kernel for exponential claims

In the setting of the [time to ruin](time-to-ruin-and-its-laplace-transform.md), for $\rho \ge 0$ let

$$\bar G_\rho(x) = \frac{\int_x^\infty e^{-\rho(y - x)} \bar P(y)\, dy}{m_1\, \tilde p_1(\rho)}, \qquad x \ge 0.$$

If the claims are exponential with mean $1$, $P(x) = 1 - e^{-x}$, then $\bar G_\rho = \bar P$ for every $\rho \ge 0$.

## Depends on

- [Time to ruin and its Laplace transform](time-to-ruin-and-its-laplace-transform.md): $\bar P$, $m_1$ and $\tilde p_1$.

## Proof depends on

The proof is a direct computation. Here $m_1 = 1$ and $p_1(x) = e^{-x}$, so $\tilde p_1(\rho) = 1/(1 + \rho)$, and $\int_x^\infty e^{-\rho(y - x)} e^{-y}\, dy = e^{-x}/(1 + \rho)$. Hence $\bar G_\rho(x) = e^{-x} = \bar P(x)$.

## Sources

- D. C. M. Dickson and G. E. Willmot, "The density of the time to ruin in the classical Poisson risk model", *ASTIN Bulletin* 35(1):45–60, 2005, <https://doi.org/10.2143/AST.35.1.583165>, Section 2 (the function $G_\rho$ of the compound geometric representation, and the closing remark on exponential claims).
