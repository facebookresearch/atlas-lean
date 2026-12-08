# Positive crop–locust coexistence equilibrium

This page concerns the coexistence equilibrium of the crop–locust–pesticide model, at which crop, locusts and pesticide are all present. It gives the locust density, the pesticide level and the total crop at this equilibrium, and the condition on the parameters under which it lies in the positive region.

**Model.** Let $C$ and $M$ be premature and mature crop biomass, $L$ locust density and $P$ pesticide concentration, with positive parameters: crop growth rate $r$, carrying capacity $K$, maturation rate $\sigma < r$, harvest rate $hE$ (harvesting rate $h$ of mature crop times harvesting effort $E$), consumption rate $\beta$, conversion efficiency $\xi$, locust self-limitation $\mu$, pesticide kill coefficient $\varphi\gamma$, spray rate $\theta$ and pesticide depletion rate $\theta_0$:

$$\dot C = rC\Big(1 - \frac{C+M}{K}\Big) - \sigma C - \beta CL,\qquad \dot M = \sigma C\Big(1 - \frac{C+M}{K}\Big) - hEM - \beta ML,$$

$$\dot L = \xi\beta(M+C)L - \varphi\gamma PL - \mu L^2,\qquad \dot P = \theta L - \theta_0 P .$$

An equilibrium is a point at which all four right-hand sides vanish. The coexistence equilibrium $E_2 = (C^*, M^*, L^*, P^*)$ is the equilibrium at which $L \neq 0$, with premature crop $C^*$, mature crop $M^*$, locust density $L^*$ and pesticide concentration $P^*$.

**Theorem.** The coexistence equilibrium $E_2 = (C^*, M^*, L^*, P^*)$ has $L^* = \frac{\beta\theta_0K\xi(r-\sigma)}{\beta^2\theta_0K\xi + \gamma\theta r\varphi + \theta_0\mu r}$, $P^* = \frac{\theta}{\theta_0}L^*$ and $C^* + M^* = \frac{K}{r}(r - \sigma - \beta L^*)$, which is positive whenever $r > \sigma$.

## Expansion

At $E_2$, eliminating $C + M$ and $P$ from $\dot C = \dot L = \dot P = 0$ gives a linear equation for $L^*$. Pesticide spraying lowers $L^*$ through the term $\gamma\theta r\varphi$ in the denominator.

## Depends on

- [Logistic growth](../../../logistic-growth-equation/logistic.md)

## Proof depends on

None.

## Sources

- Mamo DK, Bedane DS, "Modelling the effect of desert locust infestation on crop production with intervention measures", Heliyon (2021), Section 3.1, item 3, Eqs. (3)–(7), <https://doi.org/10.1016/j.heliyon.2021.e07685>, PMCID PMC8342970.
