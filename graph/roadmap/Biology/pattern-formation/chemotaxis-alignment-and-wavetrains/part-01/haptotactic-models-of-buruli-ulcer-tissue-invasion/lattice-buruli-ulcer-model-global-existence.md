# Lattice Buruli ulcer model: global existence

This page concerns a second Buruli ulcer model, in which the bacteria equation comes from a biased random walk of bacteria on a lattice and has nonlinear motility coefficients. It asks whether solutions of this cross-diffusion PDE–ODE system exist for all times.

**Model.** On a bounded smooth domain $\Omega\subset\mathbb{R}^d$, $u$, $m$, $v$ and $n$ are the volume fractions of bacteria (*Mycobacterium ulcerans*), the toxin mycolactone, normal tissue and necrotic matter. Bacteria jump between lattice sites with probabilities that depend on $(u, v, n)$, and the continuum limit of this lattice (biased random walk) approach gives the second model

$$\partial_t u = \nabla\cdot\big(D_u(u,v)\nabla u\big) - \nabla\cdot\big(\chi_1(u,v)u\nabla v\big) - \nabla\cdot\big(\chi_2(u,n)u\nabla n\big) + \alpha\frac{n}{K_n+n}u\Big(1-\frac{u}{K_u}-\frac{v}{K_v}-\frac{n}{K_n}\Big),$$

$$\partial_t m = D_m\Delta m + \delta\frac{u}{K_u+u} - \lambda m,\qquad \partial_t v = -\beta_1 v\frac{m}{K_m},\qquad \partial_t n = \beta_2\frac{v}{K_v}\frac{m}{K_m} - \gamma n,$$

with the diffusion and tactic coefficients

$$D_u(u,v) = \frac{D K_u^2K_v^2}{2(K_uK_v+uv)^2},\qquad \chi_1(u,v) = \frac{D K_uK_v u}{2(K_uK_v+uv)^2},\qquad \chi_2(u,n) = \frac{K_1K_u}{(1+n/K_n)^2(K_uK_n+un)},$$

no-flux boundary conditions, and initial data $u_0, m_0 \ge 0$ and $v_0, n_0 > 0$. Here $D$, $D_m$, $K_1$, $\alpha$, $\delta$, $\lambda$, $\beta_1$, $\beta_2$ and $\gamma$ are positive constants, $K_u$, $K_v$ and $K_n$ are the carrying capacities of $u$, $v$ and $n$, and $K_m$ is the maximal mycolactone level.

**Theorem.** A global existence result along the same lines holds for the second model, derived from a lattice (biased random walk) approach, in which the diffusion and tactic coefficients depend nonlinearly on $(u, v, n)$: the system above has a solution that exists globally in time.

## Sources

- S. Chettiparambil Mohanan, C. Surulescu and N. N. Pelen, "Mathematical modeling of Buruli ulcer spread", arXiv:2503.14230 (2025), Section 2 (modeling, the approach via random position jumps) and Section 3, paragraph after Theorem 3.8, <https://doi.org/10.48550/arXiv.2503.14230>.
