# Lyapunov estimate for the SIRVI model

This page studies a Lyapunov-type function for the SIRVI model, an SIR model with vaccination and vaccine breakthrough. It computes the time derivative of a quadratic function of the susceptible and infected fractions along solutions, and looks at the sign of that derivative.

**Model.** With population fractions $S, I, V, R \ge 0$ (susceptible, infected, vaccinated, removed), $S + I + V + R = 1$, transmission rate $\beta > 0$, vaccination rate $\nu > 0$, breakthrough (reinfection of vaccinated) rate $\alpha \ge 0$ and recovery rate $\gamma > 0$,

$$\dot S = -\beta SI - \nu S,\qquad \dot I = \beta SI + \alpha VI - \gamma I,\qquad \dot V = \nu S - \alpha VI,\qquad \dot R = \gamma I,$$

where a dot denotes the derivative with respect to time $t$. A trajectory is a solution $(S(t), I(t), V(t), R(t))$ of this system.

**Lemma.** Along a trajectory of the model, for $L = \tfrac12(S+I)^2$, $\dot L = (-\nu S + \alpha VI - \gamma I)(S+I)$, which is nonpositive along any stretch of trajectory on which $\alpha V(t) \le \gamma$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Turkyilmazoglu M, "An extended epidemic model with vaccination: Weak-immune SIRVI", Physica A (2022), Section 3, proof of Theorem 3, <https://doi.org/10.1016/j.physa.2022.127429>, PMCID PMC9033298.
