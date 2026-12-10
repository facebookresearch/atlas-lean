# Disease-free equilibria of the SIRVI model

This page describes the equilibria of the SIRVI model, an SIR model with vaccination in which vaccinated individuals can still be infected (vaccine breakthrough). It asks which states of the population the dynamics leave unchanged.

**Model.** With population fractions $S, I, V, R \ge 0$ (susceptible, infected, vaccinated, removed), $S + I + V + R = 1$, transmission rate $\beta > 0$, vaccination rate $\nu > 0$, breakthrough (reinfection of vaccinated) rate $\alpha \ge 0$ and recovery rate $\gamma > 0$,

$$\dot S = -\beta SI - \nu S,\qquad \dot I = \beta SI + \alpha VI - \gamma I,\qquad \dot V = \nu S - \alpha VI,\qquad \dot R = \gamma I,$$

where a dot denotes the derivative with respect to time $t$. An equilibrium is a point $(S, I, V, R)$ of this set at which all four right-hand sides vanish.

**Theorem.** If $\beta, \nu, \gamma > 0$, the equilibria are exactly the points with $S = I = 0$ and $V + R = 1$, $0 \le V, R \le 1$: a segment of disease-free vaccinated/removed states.

## Expansion

Setting $\dot S = 0$ with $\nu > 0$ forces $S(\beta I + \nu) = 0$, so $S = 0$; then $\dot V = -\alpha VI = 0$ and $\dot R = \gamma I = 0$ force $I = 0$, and conservation gives $V + R = 1$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Turkyilmazoglu M, "An extended epidemic model with vaccination: Weak-immune SIRVI", Physica A (2022), Section 3, Theorem 1, <https://doi.org/10.1016/j.physa.2022.127429>, PMCID PMC9033298.
