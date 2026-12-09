# Hepatitis B model: basic reproduction number

This page concerns a hepatitis B epidemic model with vaccination and a general incidence function. It asks for the basic reproduction number of the model, the threshold quantity computed at the disease-free equilibrium by the next-generation matrix method.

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

The disease-free equilibrium is $E^0 = \big(\tfrac{\Lambda}{\mu_0+\nu},\,0,\,\tfrac{\nu\Lambda}{\mu_0(\mu_0+\nu)}\big)$.

**Proposition.** The basic reproduction number of the model is

$$
\mathcal R_0 = \frac{1}{\mu_0 + \mu_1 + \beta}\;\frac{\partial f}{\partial I}\Big(\frac{\Lambda}{\mu_0+\nu},\,0\Big).
$$

## Sources

- Manh Tuan Hoang, "Dynamical analysis of a generalized hepatitis B epidemic model and its dynamically consistent discrete model", arXiv (2021). Section 2, Proposition 2 (ii) (Equilibria and the basic reproduction number). <https://doi.org/10.48550/arXiv.2112.06284>. Published version: Mathematics and Computers in Simulation 205 (2023), 291–314, <https://doi.org/10.1016/j.matcom.2022.10.006>; the locator above refers to the arXiv version.
