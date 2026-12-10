# Trivial crop–locust equilibrium is unstable

This page concerns the equilibrium of the crop–locust–pesticide model at which crop, locusts and pesticide are all absent, and asks whether a small amount of crop, locusts or pesticide near that state stays near it or moves away from it.

**Model.** Let $C$ and $M$ be premature and mature crop biomass, $L$ locust density and $P$ pesticide concentration, with positive parameters: crop growth rate $r$, carrying capacity $K$, maturation rate $\sigma < r$, harvest rate $hE$ (harvesting rate $h$ of mature crop times harvesting effort $E$), consumption rate $\beta$, conversion efficiency $\xi$, locust self-limitation $\mu$, pesticide kill coefficient $\varphi\gamma$, spray rate $\theta$ and pesticide depletion rate $\theta_0$:

$$\dot C = rC\Big(1 - \frac{C+M}{K}\Big) - \sigma C - \beta CL,\qquad \dot M = \sigma C\Big(1 - \frac{C+M}{K}\Big) - hEM - \beta ML,$$

$$\dot L = \xi\beta(M+C)L - \varphi\gamma PL - \mu L^2,\qquad \dot P = \theta L - \theta_0 P .$$

An equilibrium is a point $(C,M,L,P)$ at which all four right-hand sides vanish. The Jacobian at an equilibrium is the $4\times 4$ matrix of partial derivatives of the four right-hand sides with respect to $(C,M,L,P)$, evaluated there. An equilibrium is unstable when its Jacobian has an eigenvalue with positive real part.

**Theorem.** The trivial equilibrium is $E_0 = (0,0,0,0)$, unstable since its Jacobian has the eigenvalue $r - \sigma > 0$.

## Depends on

- [Logistic growth](../../../logistic-growth-equation/logistic.md)

## Proof depends on

None.

## Sources

- Mamo DK, Bedane DS, "Modelling the effect of desert locust infestation on crop production with intervention measures", Heliyon (2021), Section 3.2.1, Theorem 1, <https://doi.org/10.1016/j.heliyon.2021.e07685>, PMCID PMC8342970.
