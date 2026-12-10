# Quasi-invariant limit of the Lea–Coulson model

This page concerns the kinetic model of mutant-cell growth in which each existing mutant clone grows by a Poisson number of new cells, the Lea–Coulson formulation. It asks which equation the distribution of mutants satisfies when growth and mutation rates are scaled down and time is sped up in proportion.

**Kinetic model.** Let $f(v,t)$ be the distribution of the number $v$ of mutant cells, with $f(v,0) = \delta_0(v)$, so that there are no mutants at time $0$. In an elementary interaction the mutant count changes as

$$v^* = v + L(v) + \eta(t),$$

where $L(v) \ge 0$ is the growth of the existing mutant clone and $\eta(t)$ is a Poisson number of new mutations with intensity $\nu(t) = \mu e^{\beta_1 t}$ ($\beta_1$: growth rate of normal cells, $\mu$: mutation rate). In weak form, for smooth test functions $\varphi$,

$$\frac{d}{dt}\int f(v,t)\varphi(v)\,dv = \Big\langle\int\big(\varphi(v^*) - \varphi(v)\big)f(v,t)\,dv\Big\rangle,$$

where $\langle\cdot\rangle$ is the expectation over the random quantities in $v^*$. With $\hat f(\xi,t) = \int e^{-i\xi v}f(v,t)\,dv$ for real $\xi$ and $\widehat M(\xi,t) = \exp\{\mu e^{\beta_1 t}(e^{-i\xi} - 1)\}$,

$$\partial_t\hat f(\xi,t) = \widehat M(\xi,t)\int\langle e^{-i\xi L(v)}\rangle e^{-i\xi v}f(v,t)\,dv - \hat f(\xi,t).$$

In the Lea–Coulson formulation the clone growth is Poisson, $L(v) \sim \mathrm{Poisson}(\beta_2 v)$, where $\beta_2$ is the growth rate of mutant cells. The Lea–Coulson kinetic equation is the equation above with this choice of $L$. For a density $g(v,\tau)$, $G(\xi,\tau) = \int e^{-i\xi v}g(v,\tau)\,dv$ denotes its Fourier transform.

**Theorem.** Let $L(v) \sim \mathrm{Poisson}(\beta_2 v)$. Replace $\beta_1, \beta_2, \mu$ by $\varepsilon\beta_1, \varepsilon\beta_2, \varepsilon\mu$ and rescale time as $\tau = \varepsilon t$. As $\varepsilon \to 0$, the weak solution $g_\varepsilon(v,\tau) = f(v,t)$ of the Lea–Coulson kinetic equation converges to a probability density $g(v,\tau)$ whose Fourier transform $G$ solves

$$\partial_\tau G(\xi,\tau) = (e^{-i\xi} - 1)\Big(i\beta_2\,\partial_\xi G(\xi,\tau) + \mu e^{\beta_1\tau}G(\xi,\tau)\Big),$$

the evolution equation for the generating function of the Luria–Delbrück distribution in the Lea–Coulson formulation.

## Depends on

- [Luria–Delbrück distribution](ld-pmf.md)

## Proof depends on

None.

## Expansion

The scaling is the grazing (quasi-invariant) limit of kinetic theory: interactions become frequent but each changes the state only slightly. Expanding $\exp\{\varepsilon(\beta_2 v + \mu e^{\beta_1\tau})(e^{-i\xi} - 1)\}$ to first order leaves the drift-plus-jump generator above, with a remainder bounded by $\tfrac12|e^{-i\xi} - 1|^2$ times second moments of $g_\varepsilon$, which stay bounded on finite time intervals; convergence is measured in a Fourier-based metric.

## Sources

- Lorenzo Pareschi and Giuseppe Toscani, "The Kinetic Theory of Mutation Rates", *Axioms* 12 (2023), 265, <https://doi.org/10.3390/axioms12030265>. Numbering as in the preprint arXiv:2212.00146v1, <https://arxiv.org/abs/2212.00146v1>: Section 4, Theorem 1.
