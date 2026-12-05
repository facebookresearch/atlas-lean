# Bistability, saddle-node bifurcation, and hysteresis in Stommel's two-box model

In the reduced Stommel two-box thermohaline model, bistability between thermally driven and haline-driven overturning regimes occurs if and only if $\lambda > 1$ and the freshwater forcing $\mu$ lies strictly between $1$ and $(1 + \lambda)^2/(4\lambda)$.

Let $\lambda > 0$ and $\mu \ge 0$, and consider the [nondimensional reduced Stommel equation](stommel-thermohaline-reduced-dynamics.md) $\dot{y} = g(y) := \mu - f(y)$ on $y \ge 0$, where $f(y) = y(1 + \lambda|1 - y|)$.

**Monostable regime ($0 < \lambda \le 1$).** On $[0, 1)$, $f'(y) = 1 + \lambda - 2\lambda y > 1 - \lambda \ge 0$, and on $(1, \infty)$, $f'(y) = 1 - \lambda + 2\lambda y > 1 + \lambda > 0$. Thus $f$ is strictly increasing from $0$ to $+\infty$ on $[0, \infty)$, so every $\mu \ge 0$ admits a unique globally asymptotically stable equilibrium.

**Bistable regime ($\lambda > 1$).** Define $y_c = (1 + \lambda)/(2\lambda) \in (1/2, 1)$ and the upper fold threshold $\mu_c = f(y_c) = (1 + \lambda)^2/(4\lambda) > 1$.

- For $0 \le \mu < 1$, there is a unique globally stable thermal equilibrium $y_1 \in [0, 1/\lambda)$.
- At $\mu = 1$, there are exactly two equilibria: the stable thermal state $y_1 = 1/\lambda < y_c$ and the stagnation corner $y_2 = y_3 = 1$ ($q_* = 0$).
- For $1 < \mu < \mu_c$, there are **exactly three equilibria**: a stable thermal equilibrium ($q_* > 0$), an unstable intermediate thermal equilibrium, and a stable haline equilibrium ($q_* < 0$),

    $$
    y_{1,2} = \frac{1 + \lambda \mp \sqrt{(1 + \lambda)^2 - 4\lambda\mu}}{2\lambda} \in (0, 1), \qquad y_3 = \frac{\lambda - 1 + \sqrt{(\lambda - 1)^2 + 4\lambda\mu}}{2\lambda} > 1,
    $$

    satisfying $0 < y_1 < y_c < y_2 < 1 < y_3$ with exact linear stability derivatives $g'(y_1) < 0$, $g'(y_2) > 0$, and $g'(y_3) < 0$.
- At $\mu = \mu_c$, $y_1$ and $y_2$ coalesce in a saddle-node bifurcation at $y_c$ ($g(y_c) = g'(y_c) = 0$, $g''(y_c) = 2\lambda > 0$), coexisting with the stable haline state $y_3(\mu_c) > 1$.
- For $\mu > \mu_c$, only the unique globally stable haline equilibrium $y_3 > 1$ exists.

**Hysteresis loop.** Raising $\mu$ past $\mu_c$ collapses thermally driven overturning irreversibly onto $y_3$; lowering $\mu$ retains the haline branch until the stagnation corner $\mu = 1$, where overturning recovers back to the thermal branch.

## Depends on

- [Nondimensional reduced dynamics of Stommel's two-box thermohaline model](stommel-thermohaline-reduced-dynamics.md)
- [Sign of the Stommel overturning transport](../stommel-s-thermohaline-box-model/stommel-exchange-sign.md)

## Proof depends on

- [Nondimensional reduced dynamics of Stommel's two-box thermohaline model](stommel-thermohaline-reduced-dynamics.md)
- [Sign of the Stommel overturning transport](../stommel-s-thermohaline-box-model/stommel-exchange-sign.md)

## Sources

- H. Stommel, *Thermohaline convection with two stable regimes of flow*, Tellus 13(2) (1961), 224–230, [DOI:10.3402/tellusa.v13i2.9491](https://doi.org/10.3402/tellusa.v13i2.9491).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 21.3, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
- P. Cessi, *A simple box model of stochastically forced thermohaline flow*, J. Phys. Oceanogr. 24(9) (1994), 1911–1920, [DOI:10.1175/1520-0485(1994)024<1911:ASBMOS>2.0.CO;2](https://doi.org/10.1175/1520-0485(1994)024<1911:ASBMOS>2.0.CO;2).
