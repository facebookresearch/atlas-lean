# Hepatitis B model: endemic equilibrium threshold

This page concerns a hepatitis B epidemic model with vaccination and a general incidence function. It asks when the model has a positive (endemic) equilibrium, whether that equilibrium is unique, and how its coordinates are found.

Consider

$$
\begin{aligned}
S' &= \Lambda - f(S,I) - (\mu_0 + \nu)S,\\
I' &= f(S,I) - (\mu_0 + \mu_1 + \beta)I,\\
R' &= \beta I + \nu S - \mu_0 R,
\end{aligned}
$$

where $S$, $I$ and $R$ are the susceptible, infected and recovered classes, with recruitment $\Lambda$, natural mortality $\mu_0$, disease mortality $\mu_1$, recovery rate $\beta$, vaccination rate $\nu$ (all positive), and an incidence function $f$ satisfying the following conditions, where $\mathbb{R}_+ = [0,\infty)$:

- (H1) $f : \mathbb{R}_+^2 \to \mathbb{R}_+$ is differentiable, $f(S,0) = f(0,I) = 0$, and $f > 0$ for $S,I > 0$;
- (H2) $f(S,I) \le \eta S$ for some $\eta > 0$;
- (H3) $\partial_S f > 0$ and bounded for $S \ge 0$, $I > 0$;
- (H4) $\partial_I f \ge 0$;
- (H5) $I\,\partial_I f(S,I) - f(S,I) \le 0$.

The basic reproduction number of the model is

$$
\mathcal R_0 = \frac{1}{\mu_0 + \mu_1 + \beta}\;\frac{\partial f}{\partial I}\Big(\frac{\Lambda}{\mu_0+\nu},\,0\Big).
$$

**Proposition.** A positive (endemic) equilibrium exists iff $\mathcal R_0 > 1$; it is then unique, $E^* = (S^*,I^*,R^*)$ with $I^*$ the unique positive root of $f\big(\tfrac{\Lambda - (\mu_0+\mu_1+\beta)I}{\mu_0+\nu}, I\big) = (\mu_0+\mu_1+\beta)I$, $S^* = \tfrac{\Lambda - (\mu_0+\mu_1+\beta)I^*}{\mu_0+\nu}$, $R^* = \tfrac{\beta I^* + \nu S^*}{\mu_0}$.

## Sources

- Manh Tuan Hoang, "Dynamical analysis of a generalized hepatitis B epidemic model and its dynamically consistent discrete model", arXiv (2021). Section 2, Proposition 2 (iii) (Equilibria and the basic reproduction number). <https://doi.org/10.48550/arXiv.2112.06284>. Published version: Mathematics and Computers in Simulation 205 (2023), 291–314, <https://doi.org/10.1016/j.matcom.2022.10.006>; the locator above refers to the arXiv version.
