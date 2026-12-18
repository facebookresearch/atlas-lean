# Lou's theorem that diffusion in heterogeneous habitat raises total biomass above total carrying capacity

For the diffusive logistic equation in a heterogeneous habitat, the total population at equilibrium strictly exceeds the total carrying capacity for every positive diffusion rate.

Let $\Omega \subset \mathbb{R}^N$ be a bounded domain with smooth boundary, $m \in C(\bar\Omega)$ with $m \ge 0$ and $m$ nonconstant, and for $d > 0$ let $\theta_d > 0$ be the unique positive solution of $d\Delta\theta + \theta(m - \theta) = 0$ in $\Omega$ with $\partial_\nu\theta = 0$ on $\partial\Omega$, the globally stable steady state of $u_t = d\Delta u + u(m - u)$.

**Theorem (Lou, 2006).** For every $d > 0$,

$$
\int_\Omega \theta_d\,dx > \int_\Omega m\,dx,
$$

while $\theta_d \to m$ as $d \to 0$ and $\theta_d \to |\Omega|^{-1}\int_\Omega m\,dx$ as $d \to \infty$, so the total biomass tends to the total carrying capacity at both extremes. If $m$ is constant, $\theta_d = m$ and equality holds.

## Depends on

None.

## Proof depends on

- [Krein–Rutman theorem](../../../../../Analysis/operator-theory/spectral-theory/krein-rutman.md)
- [Strong maximum principle for uniformly parabolic operators](../../../../../Analysis/partial-differential-equations/weak-solutions-of-parabolic-equations/parabolic-galerkin-regularity-and-semigroups/strong-maximum-principle-for-parabolic-operators.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The heterogeneous diffusive logistic equation and existence, uniqueness and global stability of the positive steady state.
2. Integral identities obtained by testing the equation against 1 and 1/theta_d, giving strict inequality for nonconstant m.
3. Limits as d tends to 0 and to infinity and implications for competition with different diffusion rates.

## Sources

- [Y. Lou, *On the effects of migration and spatial heterogeneity on single and multiple species*, J. Differential Equations 223 (2006), 400-426](https://doi.org/10.1016/j.jde.2005.05.010)
