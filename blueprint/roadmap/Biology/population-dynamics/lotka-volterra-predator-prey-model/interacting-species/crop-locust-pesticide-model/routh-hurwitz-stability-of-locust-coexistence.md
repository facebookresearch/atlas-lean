# Routh–Hurwitz stability of locust coexistence

This page concerns the coexistence equilibrium of the crop–locust–pesticide model, at which crop, locusts and pesticide are all present. It asks which conditions on the Jacobian at this equilibrium make small perturbations of it die out.

**Model.** Let $C$ and $M$ be premature and mature crop biomass, $L$ locust density and $P$ pesticide concentration, with positive parameters: crop growth rate $r$, carrying capacity $K$, maturation rate $\sigma < r$, harvest rate $hE$ (harvesting rate $h$ of mature crop times harvesting effort $E$), consumption rate $\beta$, conversion efficiency $\xi$, locust self-limitation $\mu$, pesticide kill coefficient $\varphi\gamma$, spray rate $\theta$ and pesticide depletion rate $\theta_0$:

$$\dot C = rC\Big(1 - \frac{C+M}{K}\Big) - \sigma C - \beta CL,\qquad \dot M = \sigma C\Big(1 - \frac{C+M}{K}\Big) - hEM - \beta ML,$$

$$\dot L = \xi\beta(M+C)L - \varphi\gamma PL - \mu L^2,\qquad \dot P = \theta L - \theta_0 P .$$

The coexistence equilibrium $E_2 = (C^*, M^*, L^*, P^*)$ is the equilibrium of the model with $L \neq 0$, with premature crop $C^*$, mature crop $M^*$, locust density $L^*$ and pesticide concentration $P^*$. The Jacobian $J(E_2)$ is the $4\times 4$ matrix of partial derivatives of the four right-hand sides with respect to $(C,M,L,P)$, evaluated at $E_2$. Its characteristic polynomial is the quartic $\det(\lambda I - J(E_2)) = \lambda^4 + c_1\lambda^3 + c_2\lambda^2 + c_3\lambda + c_4$, where $I$ is the $4\times 4$ identity matrix, and this formula defines the coefficients $c_1, c_2, c_3, c_4$. The Routh–Hurwitz conditions on this quartic are $c_1 > 0$, $c_1c_2 - c_3 > 0$, $c_3(c_1c_2 - c_3) - c_1^2c_4 > 0$ and $c_4 > 0$. The equilibrium $E_2$ is locally asymptotically stable when every solution that starts close enough to $E_2$ stays close to $E_2$ and tends to $E_2$ as time grows.

**Theorem.** For the coexistence equilibrium $E_2$, its local stability is decided by the Routh–Hurwitz conditions on the quartic characteristic polynomial of the Jacobian $J(E_2)$, in this sense: if $c_1 > 0$, $c_1c_2 - c_3 > 0$, $c_3(c_1c_2 - c_3) - c_1^2c_4 > 0$ and $c_4 > 0$, then $E_2$ is locally asymptotically stable.

## Expansion

The Jacobian entry $2\mu L^* + \gamma\varphi P^* - \beta\xi(C^* + M^*)$ in the locust row equals $\mu L^*$ by the equilibrium relation $\xi\beta(C^*+M^*) = \varphi\gamma P^* + \mu L^*$, so it is automatically positive at $E_2$.

## Depends on

- [Logistic growth](../../../logistic-growth-equation/logistic.md)
- [Positive crop–locust coexistence equilibrium](positive-crop-locust-coexistence-equilibrium.md)

## Proof depends on

- [Positive crop–locust coexistence equilibrium](positive-crop-locust-coexistence-equilibrium.md)

## Sources

- Mamo DK, Bedane DS, "Modelling the effect of desert locust infestation on crop production with intervention measures", Heliyon (2021), Section 3.2.2, Eqs. (10)–(11), <https://doi.org/10.1016/j.heliyon.2021.e07685>, PMCID PMC8342970.
