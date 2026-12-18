# He-Ni global dynamics of Lotka-Volterra competition-diffusion in heterogeneous environments

For weakly competing Lotka–Volterra species diffusing in a heterogeneous habitat, outside one degenerate case every pair of diffusion rates yields a globally asymptotically stable steady state.

Let $\Omega \subset \mathbb{R}^N$ be a bounded domain with smooth boundary, $m \in C^\alpha(\bar\Omega)$ nonnegative and nonconstant, $b, c > 0$ with $bc \le 1$, and $d_1, d_2 > 0$. Consider $u_t = d_1\Delta u + u(m - u - bv)$, $v_t = d_2\Delta v + v(m - cu - v)$ in $\Omega$ with no-flux boundary conditions, and nonnegative initial data with $u(\cdot, 0) \not\equiv 0$, $v(\cdot, 0) \not\equiv 0$. The semitrivial steady states are $(\theta_{d_1}, 0)$ and $(0, \theta_{d_2})$, where $\theta_d$ is the positive solution of $d\Delta\theta + \theta(m - \theta) = 0$ with no-flux conditions.

**Theorem (He and Ni, 2016).** If $(b, c, d_1, d_2)$ is not in the degenerate case $b = c = 1$, $d_1 = d_2$, then exactly one of the following holds: $(\theta_{d_1}, 0)$ is globally asymptotically stable; $(0, \theta_{d_2})$ is globally asymptotically stable; or there is a unique coexistence steady state $(u^*, v^*)$ with $u^*, v^* > 0$, and it is globally asymptotically stable. In the degenerate case $b = c = 1$, $d_1 = d_2 = d$, the positive steady states form the continuum

$$
\bigl\{(t\,\theta_d,\ (1 - t)\,\theta_d) : 0 < t < 1\bigr\}.
$$

For $b = c = 1$ and $d_1 < d_2$ the slower diffuser excludes the faster one, $(\theta_{d_1}, 0)$ being globally asymptotically stable.

## Depends on

None.

## Proof depends on

- [Strong maximum principle for uniformly parabolic operators](../../../../../Analysis/partial-differential-equations/weak-solutions-of-parabolic-equations/parabolic-galerkin-regularity-and-semigroups/strong-maximum-principle-for-parabolic-operators.md)
- [Krein–Rutman theorem](../../../../../Analysis/operator-theory/spectral-theory/krein-rutman.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The competition–diffusion system, its semitrivial steady states and their linear stability via principal eigenvalues.
2. Monotone dynamical systems structure, and uniqueness of coexistence states when bc <= 1 outside the degenerate case.
3. Global convergence and the partition of the diffusion-rate plane; the degenerate continuum.

## Sources

- [X. He and W.-M. Ni, *Global dynamics of the Lotka-Volterra competition-diffusion system: diffusion and spatial heterogeneity I*, Comm. Pure Appl. Math. 69 (2016), 981-1014](https://doi.org/10.1002/cpa.21596)
