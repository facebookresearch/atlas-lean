# Hepatitis B model: positivity and boundedness

This page concerns a hepatitis B epidemic model with vaccination and a general incidence function. It asks whether solutions that start with non-negative compartment sizes stay non-negative, and whether they stay in a bounded region for large times.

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

**Proposition.** $\mathbb{R}_+^3$ is positively invariant and solutions are ultimately bounded.

## Sources

- Manh Tuan Hoang, "Dynamical analysis of a generalized hepatitis B epidemic model and its dynamically consistent discrete model", arXiv (2021). Section 2, Proposition 1 (Positivity and boundedness). <https://doi.org/10.48550/arXiv.2112.06284>. Published version: Mathematics and Computers in Simulation 205 (2023), 291–314, <https://doi.org/10.1016/j.matcom.2022.10.006>; the locator above refers to the arXiv version.
