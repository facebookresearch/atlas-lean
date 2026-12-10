# Initial growth of the SIRVI epidemic iff R0 > 1

This page asks when an epidemic in the SIRVI model, an SIR model with vaccination and vaccine breakthrough, starts by growing. That is, it asks when the infected fraction increases at the initial time, for a population with no vaccinated or removed individuals at the start.

**Model.** With population fractions $S, I, V, R \ge 0$ (susceptible, infected, vaccinated, removed), $S + I + V + R = 1$, transmission rate $\beta > 0$, vaccination rate $\nu > 0$, breakthrough (reinfection of vaccinated) rate $\alpha \ge 0$ and recovery rate $\gamma > 0$,

$$\dot S = -\beta SI - \nu S,\qquad \dot I = \beta SI + \alpha VI - \gamma I,\qquad \dot V = \nu S - \alpha VI,\qquad \dot R = \gamma I,$$

where a dot denotes the derivative with respect to time $t$, with $S(0) = 1-\eta$, $I(0) = \eta$, $V(0) = R(0) = 0$, where $0 < \eta \le 1$ is the initial infected fraction (at $\eta = 0$ there is no epidemic and $\dot I(0) = 0$ whatever $\mathcal R_0$). The reproduction number is $\mathcal{R}_0 = (\beta S_0 + \alpha V_0)/\gamma$, where $S_0 = S(0)$ and $V_0 = V(0)$, equal to $\beta(1-\eta)/\gamma$ for these initial data.

**Theorem.** For these initial data with $0 < \eta \le 1$, the epidemic initially grows, $\dot I(0) > 0$, iff $\mathcal{R}_0 > 1$.

## Depends on

- [Basic reproduction number](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

None.

## Sources

- Turkyilmazoglu M, "An extended epidemic model with vaccination: Weak-immune SIRVI", Physica A (2022), Section 4, Corollary, <https://doi.org/10.1016/j.physa.2022.127429>, PMCID PMC9033298.
