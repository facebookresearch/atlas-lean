# Equal mean mutant growth in both formulations

This page compares the original Luria–Delbrück and the Lea–Coulson formulations of mutant-cell growth within one kinetic model. It asks how the mean number of mutants evolves when clones grow deterministically and when they grow by a Poisson number of new cells.

**Kinetic model.** Let $f(v,t)$ be the distribution of the number $v$ of mutant cells, with $f(v,0) = \delta_0(v)$, so that there are no mutants at time $0$. In an elementary interaction the mutant count changes as

$$v^* = v + L(v) + \eta(t),$$

where $L(v) \ge 0$ is the growth of the existing mutant clone and $\eta(t)$ is a Poisson number of new mutations with intensity $\nu(t) = \mu e^{\beta_1 t}$ ($\beta_1$: growth rate of normal cells, $\mu$: mutation rate). In weak form, for smooth test functions $\varphi$,

$$\frac{d}{dt}\int f(v,t)\varphi(v)\,dv = \Big\langle\int\big(\varphi(v^*) - \varphi(v)\big)f(v,t)\,dv\Big\rangle,$$

where $\langle\cdot\rangle$ is the expectation over the random quantities in $v^*$. Deterministic growth $L(v) = \beta_2 v$, where $\beta_2$ is the growth rate of mutant cells, corresponds to the original Luria–Delbrück formulation, and Poisson growth $L(v) \sim \mathrm{Poisson}(\beta_2 v)$ to the Lea–Coulson formulation. The mean number of mutants is $m(t) = \int v f(v,t)\,dv$.

**Proposition.** Let $f$ solve the kinetic equation either with $L(v) = \beta_2 v$ or with $L(v) \sim \mathrm{Poisson}(\beta_2 v)$. In both cases the mean number of mutants grows identically, so the two formulations differ only in fluctuations.

## Depends on

None.

## Proof depends on

None.

## Sources

- Lorenzo Pareschi and Giuseppe Toscani, "The Kinetic Theory of Mutation Rates", *Axioms* 12 (2023), 265, <https://doi.org/10.3390/axioms12030265>. Numbering as in the preprint arXiv:2212.00146v1, <https://arxiv.org/abs/2212.00146v1>: Section 3 (mean-value equation derived from the kinetic equation for the mutant density).
