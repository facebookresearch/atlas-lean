# Linearization at SIRVI disease-free equilibria

This page linearizes the SIRVI model, an SIR model with vaccination and vaccine breakthrough, at its disease-free equilibria. It asks whether a small number of infected individuals introduced into a disease-free vaccinated/removed state dies out or grows.

**Model.** With population fractions $S, I, V, R \ge 0$ (susceptible, infected, vaccinated, removed), $S + I + V + R = 1$, transmission rate $\beta > 0$, vaccination rate $\nu > 0$, breakthrough (reinfection of vaccinated) rate $\alpha \ge 0$ and recovery rate $\gamma > 0$,

$$\dot S = -\beta SI - \nu S,\qquad \dot I = \beta SI + \alpha VI - \gamma I,\qquad \dot V = \nu S - \alpha VI,\qquad \dot R = \gamma I,$$

where a dot denotes the derivative with respect to time $t$. The disease-free equilibria are the points with $S = I = 0$ and $V + R = 1$, $0 \le V, R \le 1$. The Jacobian is the $4 \times 4$ matrix of partial derivatives of the four right-hand sides with respect to $(S, I, V, R)$. The infected direction is the eigendirection of the eigenvalue $\alpha V - \gamma$, which comes from the $I$ equation; it is linearly stable when this eigenvalue is negative and unstable when it is positive.

**Theorem.** Let $\beta, \nu, \gamma > 0$, $\alpha \ge 0$, and let $(S, I, V, R)$ be a disease-free equilibrium, $S = I = 0$, $V + R = 1$. At such a point the Jacobian has eigenvalues $0$ (twice), $-\nu$ and $\alpha V - \gamma$; the infected direction is linearly stable when $\alpha V < \gamma$ and unstable when $\alpha V > \gamma$. Thus a disease-free state with too large a vaccinated fraction can be reinvaded through vaccine breakthrough.

## Expansion

At $S = I = 0$ the Jacobian is block triangular with diagonal entries $-\nu$ (from $S$), $\alpha V + \beta S - \gamma = \alpha V - \gamma$ (from $I$) and zeros for $V$ and $R$, reflecting the continuum of equilibria. With full protection ($\alpha = 0$) the infected eigenvalue is $-\gamma < 0$, so the infected direction is stable for every $V$. Because $\dot S \le -\nu S$, $S(t) \le S_0e^{-\nu t} \to 0$ with $S_0 = S(0)$, so in the long run new infections come only from vaccine breakthrough; with full protection ($\alpha = 0$) the model reduces to an SIR model with vaccination.

## Depends on

- [Disease-free equilibria of the SIRVI model](disease-free-equilibria-of-the-sirvi-model.md)

## Proof depends on

None.

## Sources

- Turkyilmazoglu M, "An extended epidemic model with vaccination: Weak-immune SIRVI", Physica A (2022), Section 3, Theorem 2 and its proof, <https://doi.org/10.1016/j.physa.2022.127429>, PMCID PMC9033298.
