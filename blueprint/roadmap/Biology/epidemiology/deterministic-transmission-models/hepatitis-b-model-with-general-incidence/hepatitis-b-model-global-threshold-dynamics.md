# Hepatitis B model: global threshold dynamics

This page concerns the long-time behaviour of a hepatitis B epidemic model with vaccination and a general incidence function. It asks which equilibrium attracts the solutions, depending on whether the basic reproduction number is at most one or larger than one.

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

The disease-free equilibrium is $E^0 = \big(\tfrac{\Lambda}{\mu_0+\nu},\,0,\,\tfrac{\nu\Lambda}{\mu_0(\mu_0+\nu)}\big)$ and the basic reproduction number is

$$
\mathcal R_0 = \frac{1}{\mu_0 + \mu_1 + \beta}\;\frac{\partial f}{\partial I}\Big(\frac{\Lambda}{\mu_0+\nu},\,0\Big).
$$

When $\mathcal R_0 > 1$, $E^* = (S^*,I^*,R^*)$ is the positive (endemic) equilibrium: $I^*$ is the unique positive root of $f\big(\tfrac{\Lambda - (\mu_0+\mu_1+\beta)I}{\mu_0+\nu}, I\big) = (\mu_0+\mu_1+\beta)I$, $S^* = \tfrac{\Lambda - (\mu_0+\mu_1+\beta)I^*}{\mu_0+\nu}$ and $R^* = \tfrac{\beta I^* + \nu S^*}{\mu_0}$.

**Theorem.** If $\mathcal R_0 \le 1$, $E^0$ is globally asymptotically stable. If $\mathcal R_0 > 1$, $E^*$ is globally asymptotically stable for all initial data with $I(0) > 0$.

## Expansion

Since $R$ does not feed back, it suffices to study the planar $(S,I)$ system. For $\mathcal R_0 \le 1$ the Lyapunov function $V(S) + I$, with $V(S) = S - S_0 - \int_{S_0}^S f(S_0,I)/f(\tau,I)\,d\tau$, works because (H5) makes $f(S,I)/I$ non-increasing in $I$, so $f(S_0,I) \le \partial_I f(S_0,0)\,I$. For $\mathcal R_0 > 1$ the Bendixson–Dulac criterion with multiplier $1/I$ rules out periodic orbits in the positive quadrant, the disease-free equilibrium is a saddle repelling the interior, and Poincaré–Bendixson gives global convergence to $E^*$.

## Sources

- Manh Tuan Hoang, "Dynamical analysis of a generalized hepatitis B epidemic model and its dynamically consistent discrete model", arXiv (2021). Section 2, Theorem 3 (from Theorems 1 and 2). <https://doi.org/10.48550/arXiv.2112.06284>. Published version: Mathematics and Computers in Simulation 205 (2023), 291–314, <https://doi.org/10.1016/j.matcom.2022.10.006>; the locator above refers to the arXiv version.
