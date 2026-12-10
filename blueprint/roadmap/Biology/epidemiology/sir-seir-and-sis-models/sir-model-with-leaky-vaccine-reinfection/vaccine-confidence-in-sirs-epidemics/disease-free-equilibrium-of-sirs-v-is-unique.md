# Disease-free equilibrium of SIRS-V is unique

This page asks which infection-free steady states an SIRS epidemic model has when vaccination saturates at a vaccine-confidence level, for every value of that confidence level.

**Model (SIRS-$V_\kappa$).** Population fractions $S,I,R,V\ge0$ of susceptible, infected, recovered and vaccinated individuals with $S+I+R+V=1$ evolve by

$$\dot S=-\beta SI-\rho\Bigl(1-\frac V\kappa\Bigr)S+\omega R,\qquad \dot I=\beta SI-\gamma I,$$

$$\dot R=\gamma I-\omega R-\rho\Bigl(1-\frac V\kappa\Bigr)R,\qquad \dot V=\rho\Bigl(1-\frac V\kappa\Bigr)(S+R),$$

with transmission rate $\beta$, recovery rate $\gamma$, waning-immunity rate $\omega$, vaccine roll-out rate $\rho$, all positive, and *vaccine confidence* $\kappa>0$: the vaccinated fraction behaves like a logistic population with carrying capacity $\kappa$, and $1/\kappa$ measures vaccine hesitancy. Let $\underline\kappa=\min\{1,\kappa\}$. States are restricted to the admissible set $\mathcal S$ of all $(S,I,R,V)$ with $S,I,R,V\ge0$, $S+I+R+V=1$ and $0\le V\le\underline\kappa$, which is invariant: if $V(t_0)\in[0,\underline\kappa]$ then $V(t)\in[0,\underline\kappa]$ for all $t\ge t_0$. (Without this restriction, for $\kappa<1$ the point $(0,0,0,1)$ is a second disease-free equilibrium.)

An *equilibrium* is a point of $\mathcal S$ where $\dot S=\dot I=\dot R=\dot V=0$; it is *disease-free* if $I=0$.

**Proposition.** There is always a unique disease-free equilibrium $(S,I,R,V)=(1-\underline\kappa,0,0,\underline\kappa)$.

## Expansion

1. $V$ increases monotonically toward $\underline\kappa$, and every equilibrium has $V=\kappa$ or $S+R=0$. With $I=0$, the first case gives $R=0$ (from $\dot R=0$) and $S=1-\kappa$, and the second gives $V=1$; inside $\mathcal S$ (where $V\le\underline\kappa$) the first case occurs only for $\kappa\le1$ and the second only for $\kappa\ge1$, and both give the disease-free point $(1-\underline\kappa,0,0,\underline\kappa)$.

## Sources

- C. H. Leung, M. E. Gibbs, P. E. Paré, *The impact of vaccine hesitancy on epidemic spreading*, arXiv:2109.14000 (Section III, Proposition 1). <https://doi.org/10.48550/arXiv.2109.14000> Published version: 2022 American Control Conference (ACC) (2022) 3656–3661, <https://doi.org/10.23919/acc53348.2022.9867327>.
