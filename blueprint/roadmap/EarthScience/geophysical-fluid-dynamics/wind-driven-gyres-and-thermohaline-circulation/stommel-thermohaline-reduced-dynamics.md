# Nondimensional reduced dynamics of Stommel's two-box thermohaline model

In the fast-temperature-restoring limit of Stommel's two-box thermohaline model, the inter-box temperature contrast is held fixed while the dimensionless salinity contrast evolves under a scalar ordinary differential equation driven by freshwater forcing and density-controlled overturning.

Start from two well-mixed ocean boxes of equal volume $V > 0$ (equatorial box 1 and polar box 2) governed by [closed-loop salt conservation](../stommel-s-thermohaline-box-model/overturning-total-salt-deriv.md) and density-driven [Stommel overturning transport](../stommel-s-thermohaline-box-model/stommel-exchange-sign.md) $q = k(\alpha\Delta T - \beta\Delta S)$ ($k, \alpha, \beta > 0$), where $\Delta T = T_1 - T_2$ and $\Delta S = S_1 - S_2$. Under rapid atmospheric thermal relaxation ($\Delta T \equiv \Delta T_0 > 0$), linear diffusive salinity exchange rate $d > 0$, and antisymmetric virtual salt flux forcing $\pm F_S$ ($F_S \ge 0$), the dimensional box salinity budgets are

$$
V\frac{dS_1}{dt} = F_S - |q|(S_1 - S_2) - \frac{V d}{2}(S_1 - S_2), \qquad V\frac{dS_2}{dt} = -F_S + |q|(S_1 - S_2) + \frac{V d}{2}(S_1 - S_2),
$$

so subtracting gives $V\frac{d(\Delta S)}{dt} = 2F_S - (2|q| + V d)\Delta S$. Defining the dimensionless salinity contrast $y$, overturning coupling $\lambda$, freshwater forcing $\mu$, and dimensionless time $\tau$ by

$$
y = \frac{\beta\,\Delta S}{\alpha\,\Delta T_0}, \qquad \lambda = \frac{2 k \alpha \Delta T_0}{V d} > 0, \qquad \mu = \frac{2\beta F_S}{V d \alpha \Delta T_0} \ge 0, \qquad \tau = d\,t,
$$

yields the **nondimensional reduced Stommel thermohaline equation**

$$
\frac{dy}{d\tau} = g(y) := \mu - y\bigl(1 + \lambda\,|1 - y|\bigr), \qquad y \ge 0,
$$

with dimensionless overturning transport $q_* = 1 - y$: $y < 1$ ($q_* > 0$) corresponds to thermally driven polar sinking, $y > 1$ ($q_* < 0$) corresponds to salinity-driven reversed overturning, and $y = 1$ ($q_* = 0$) is the stagnation point.

## Depends on

- [Sign of the Stommel overturning transport](../stommel-s-thermohaline-box-model/stommel-exchange-sign.md)
- [Total salt of the closed overturning loop changes only by forcing](../stommel-s-thermohaline-box-model/overturning-total-salt-deriv.md)

## Proof depends on

None.

## Sources

- H. Stommel, *Thermohaline convection with two stable regimes of flow*, Tellus 13(2) (1961), 224–230, [DOI:10.3402/tellusa.v13i2.9491](https://doi.org/10.3402/tellusa.v13i2.9491).
- P. Cessi, *A simple box model of stochastically forced thermohaline flow*, J. Phys. Oceanogr. 24(9) (1994), 1911–1920, Section 2, [DOI:10.1175/1520-0485(1994)024<1911:ASBMOS>2.0.CO;2](https://doi.org/10.1175/1520-0485(1994)024<1911:ASBMOS>2.0.CO;2).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 21.3, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
