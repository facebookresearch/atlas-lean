# Locust-free equilibrium and locust invasion

This page concerns the equilibrium of the crop–locust–pesticide model at which crop is present but locusts and pesticide are absent. It asks where this equilibrium lies and whether a small locust population brought into such a crop can grow.

**Model.** Let $C$ and $M$ be premature and mature crop biomass, $L$ locust density and $P$ pesticide concentration, with positive parameters: crop growth rate $r$, carrying capacity $K$, maturation rate $\sigma < r$, harvest rate $hE$ (harvesting rate $h$ of mature crop times harvesting effort $E$), consumption rate $\beta$, conversion efficiency $\xi$, locust self-limitation $\mu$, pesticide kill coefficient $\varphi\gamma$, spray rate $\theta$ and pesticide depletion rate $\theta_0$:

$$\dot C = rC\Big(1 - \frac{C+M}{K}\Big) - \sigma C - \beta CL,\qquad \dot M = \sigma C\Big(1 - \frac{C+M}{K}\Big) - hEM - \beta ML,$$

$$\dot L = \xi\beta(M+C)L - \varphi\gamma PL - \mu L^2,\qquad \dot P = \theta L - \theta_0 P .$$

An equilibrium is a point $(C,M,L,P)$ at which all four right-hand sides vanish, and it is locust-free when $L = 0$. The Jacobian at an equilibrium is the $4\times 4$ matrix of partial derivatives of the four right-hand sides with respect to $(C,M,L,P)$, evaluated there. The locust direction at a locust-free equilibrium is the eigenvalue of the Jacobian that belongs to small perturbations of $L$, and an equilibrium is unstable when its Jacobian has an eigenvalue with positive real part.

**Theorem.** The model has the locust-free equilibrium $E_1 = \Big(\frac{hEK(r-\sigma)}{hEr + \sigma^2},\ \frac{K\sigma^2(r-\sigma)}{r(hEr+\sigma^2)},\ 0,\ 0\Big)$, with total crop $C+M = K(r-\sigma)/r$. It is always unstable: the locust direction has eigenvalue $\xi\beta K(r-\sigma)/r > 0$, so locusts invade any locust-free crop.

## Expansion

With $L = 0$, $\dot C = 0$ gives $C + M = K(r-\sigma)/r$ and $\dot M = 0$ then gives $M = \sigma^2C/(rhE)$, which yields $E_1$. At $E_1$ the per-capita locust growth rate is $\xi\beta(C+M) = \xi\beta K(r-\sigma)/r$, positive because locusts face no density-independent mortality in the model.

## Depends on

- [Logistic growth](../../../logistic-growth-equation/logistic.md)

## Proof depends on

None.

## Sources

- Mamo DK, Bedane DS, "Modelling the effect of desert locust infestation on crop production with intervention measures", Heliyon (2021), Section 3.1, item 2, and Section 3.2.1, Theorem 2, <https://doi.org/10.1016/j.heliyon.2021.e07685>, PMCID PMC8342970.
