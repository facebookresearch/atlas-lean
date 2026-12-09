# Quasi-invariant limit of Luria–Delbrück growth

This page concerns the kinetic model of mutant-cell growth in which each existing mutant clone grows deterministically, as in the original Luria–Delbrück formulation. It asks which equation the distribution of mutants satisfies when growth and mutation rates are scaled down and time is sped up in proportion.

**Kinetic model.** Let $f(v,t)$ be the distribution of the number $v$ of mutant cells, with $f(v,0) = \delta_0(v)$, so that there are no mutants at time $0$. In an elementary interaction the mutant count changes as

$$v^* = v + L(v) + \eta(t),$$

where $L(v) \ge 0$ is the growth of the existing mutant clone and $\eta(t)$ is a Poisson number of new mutations with intensity $\nu(t) = \mu e^{\beta_1 t}$ ($\beta_1$: growth rate of normal cells, $\mu$: mutation rate). In weak form, for smooth test functions $\varphi$,

$$\frac{d}{dt}\int f(v,t)\varphi(v)\,dv = \Big\langle\int\big(\varphi(v^*) - \varphi(v)\big)f(v,t)\,dv\Big\rangle,$$

where $\langle\cdot\rangle$ is the expectation over the random quantities in $v^*$. With $\hat f(\xi,t) = \int e^{-i\xi v}f(v,t)\,dv$ for real $\xi$ and $\widehat M(\xi,t) = \exp\{\mu e^{\beta_1 t}(e^{-i\xi} - 1)\}$,

$$\partial_t\hat f(\xi,t) = \widehat M(\xi,t)\int\langle e^{-i\xi L(v)}\rangle e^{-i\xi v}f(v,t)\,dv - \hat f(\xi,t).$$

Deterministic growth $L(v) = \beta_2 v$, where $\beta_2$ is the growth rate of mutant cells, corresponds to the original Luria–Delbrück formulation. For a density $g(v,\tau)$, $G(\xi,\tau) = \int e^{-i\xi v}g(v,\tau)\,dv$ denotes its Fourier transform.

**Theorem.** Let $L(v) = \beta_2 v$. Replace $\beta_1, \beta_2, \mu$ by $\varepsilon\beta_1, \varepsilon\beta_2, \varepsilon\mu$, rescale time as $\tau = \varepsilon t$ and let $\varepsilon \to 0$. For deterministic clone growth the same limit gives convergence of the weak solution $g_\varepsilon(v,\tau) = f(v,t)$ of the kinetic equation to a limit $g(v,\tau)$ whose Fourier transform $G$ solves

$$\partial_\tau G(\xi,\tau) = \beta_2\xi\,\partial_\xi G(\xi,\tau) + \mu e^{\beta_1\tau}(e^{-i\xi} - 1)G(\xi,\tau),$$

the original Luria–Delbrück formulation.

## Depends on

- [Luria–Delbrück distribution](ld-pmf.md)

## Proof depends on

None.

## Expansion

The scaling is the grazing (quasi-invariant) limit of kinetic theory: interactions become frequent but each changes the state only slightly. Convergence is measured in a Fourier-based metric.

## Sources

- Lorenzo Pareschi and Giuseppe Toscani, "The Kinetic Theory of Mutation Rates", *Axioms* 12 (2023), 265, <https://doi.org/10.3390/axioms12030265>. Numbering as in the preprint arXiv:2212.00146v1, <https://arxiv.org/abs/2212.00146v1>: Section 4, the paragraph following Theorem 1 (limit equation for the classical Luria–Delbrück distribution).
