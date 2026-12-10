# When an SIRS-V endemic equilibrium exists

This page asks for which parameter values an SIRS epidemic model, in which vaccination saturates at a vaccine-confidence level, has a steady state with the infection still present.

**Model (SIRS-$V_\kappa$).** Population fractions $S,I,R,V\ge0$ of susceptible, infected, recovered and vaccinated individuals with $S+I+R+V=1$ evolve by

$$\dot S=-\beta SI-\rho\Bigl(1-\frac V\kappa\Bigr)S+\omega R,\qquad \dot I=\beta SI-\gamma I,$$

$$\dot R=\gamma I-\omega R-\rho\Bigl(1-\frac V\kappa\Bigr)R,\qquad \dot V=\rho\Bigl(1-\frac V\kappa\Bigr)(S+R),$$

with transmission rate $\beta$, recovery rate $\gamma$, waning-immunity rate $\omega$, vaccine roll-out rate $\rho$, all positive, and *vaccine confidence* $\kappa>0$: the vaccinated fraction behaves like a logistic population with carrying capacity $\kappa$, and $1/\kappa$ measures vaccine hesitancy. Let $\underline\kappa=\min\{1,\kappa\}$. States are restricted to the admissible set $\mathcal S$ of all $(S,I,R,V)$ with $S,I,R,V\ge0$, $S+I+R+V=1$ and $0\le V\le\underline\kappa$, which is invariant: if $V(t_0)\in[0,\underline\kappa]$ then $V(t)\in[0,\underline\kappa]$ for all $t\ge t_0$.

An *equilibrium* is a point of $\mathcal S$ where $\dot S=\dot I=\dot R=\dot V=0$; it is *endemic* if $I>0$.

**Lemma.** An endemic equilibrium exists if and only if $\kappa<1-\gamma/\beta$, i.e. $(1-\kappa)\beta/\gamma>1$.

## Expansion

1. At an endemic equilibrium, $\dot I=0$ gives $S=\gamma/\beta$, $\dot V=0$ with $S+R>0$ gives $V=\kappa$, and $\dot R=0$ gives $I/R=\omega/\gamma$; the simplex constraint fixes $I$ and $R$, positive iff $1-\kappa-\gamma/\beta>0$.

## Sources

- C. H. Leung, M. E. Gibbs, P. E. Paré, *The impact of vaccine hesitancy on epidemic spreading*, arXiv:2109.14000 (Section III, Lemma 3.2). <https://doi.org/10.48550/arXiv.2109.14000> Published version: 2022 American Control Conference (ACC) (2022) 3656–3661, <https://doi.org/10.23919/acc53348.2022.9867327>.
