# Disease-free SIRS-V equilibrium global stability

This page asks when every admissible trajectory of an SIRS epidemic model, in which vaccination saturates at a vaccine-confidence level, is drawn to the infection-free steady state.

**Model (SIRS-$V_\kappa$).** Population fractions $S,I,R,V\ge0$ of susceptible, infected, recovered and vaccinated individuals with $S+I+R+V=1$ evolve by

$$\dot S=-\beta SI-\rho\Bigl(1-\frac V\kappa\Bigr)S+\omega R,\qquad \dot I=\beta SI-\gamma I,$$

$$\dot R=\gamma I-\omega R-\rho\Bigl(1-\frac V\kappa\Bigr)R,\qquad \dot V=\rho\Bigl(1-\frac V\kappa\Bigr)(S+R),$$

with transmission rate $\beta$, recovery rate $\gamma$, waning-immunity rate $\omega$, vaccine roll-out rate $\rho$, all positive, and *vaccine confidence* $\kappa>0$: the vaccinated fraction behaves like a logistic population with carrying capacity $\kappa$, and $1/\kappa$ measures vaccine hesitancy. Let $\underline\kappa=\min\{1,\kappa\}$. States are restricted to the admissible set $\mathcal S$ of all $(S,I,R,V)$ with $S,I,R,V\ge0$, $S+I+R+V=1$ and $0\le V\le\underline\kappa$, which is invariant: if $V(t_0)\in[0,\underline\kappa]$ then $V(t)\in[0,\underline\kappa]$ for all $t\ge t_0$.

An *equilibrium* is a point of $\mathcal S$ where $\dot S=\dot I=\dot R=\dot V=0$; the *disease-free equilibrium* is the equilibrium with $I=0$, the point $(S,I,R,V)=(1-\underline\kappa,0,0,\underline\kappa)$. It is *globally asymptotically stable* if it is stable and every solution starting in $\mathcal S$ converges to it as $t\to\infty$.

**Theorem.** The disease-free equilibrium is globally asymptotically stable if and only if $(1-\kappa)\,\beta/\gamma\le1$.

## Expansion

1. For global stability, $V(t)\to\underline\kappa$, so eventually $S\le1-\kappa+\epsilon$ and $\dot I\le(\beta(1-\kappa+\epsilon)-\gamma)I$; when $(1-\kappa)\beta\le\gamma$ a Lyapunov / asymptotically autonomous argument gives $I\to0$, while if $(1-\kappa)\beta>\gamma$ the disease-free point is unstable.

## Sources

- C. H. Leung, M. E. Gibbs, P. E. Paré, *The impact of vaccine hesitancy on epidemic spreading*, arXiv:2109.14000 (Section III, Theorem 1). <https://doi.org/10.48550/arXiv.2109.14000> Published version: 2022 American Control Conference (ACC) (2022) 3656–3661, <https://doi.org/10.23919/acc53348.2022.9867327>.
