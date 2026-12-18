# Conway-Smoller global analysis of predator-prey equations with an Allee effect

For a predator–prey system with a strong Allee effect in the prey, an inefficient predator dies out while the prey settles at extinction, the threshold or the carrying capacity; for efficient predators the coexistence equilibrium's stability is decided by the slope of the prey growth rate.

Let $u' = uf(u) - uv$, $v' = v(-\gamma + u)$ on $\mathbb{R}^2_+$, with $\gamma > 0$ and $f \in C^2$ satisfying $f(u) < 0$ on $(0, \theta)$, $f > 0$ on $(\theta, 1)$, $f(u) < 0$ for $u > 1$, and $f'(\theta) > 0 > f'(1)$, where $0 < \theta < 1$ (strong Allee effect with threshold $\theta$ and carrying capacity $1$).

**Theorem (Conway and Smoller, 1986).** (i) If $\gamma > 1$, then $v(t) \to 0$ for every solution, and every solution with $u(0), v(0) > 0$ converges to $(0, 0)$, $(1, 0)$ or $(\theta, 0)$; those converging to the saddle $(\theta, 0)$ form the interior branch of its one-dimensional stable manifold. (ii) If $\theta < \gamma < 1$, the unique positive equilibrium is $(\gamma, f(\gamma))$, whose Jacobian satisfies

$$
\operatorname{tr}J = \gamma f'(\gamma), \qquad \det J = \gamma f(\gamma) > 0,
$$

so it is linearly stable if $f'(\gamma) < 0$ and linearly unstable if $f'(\gamma) > 0$. Conway and Smoller further analyse the global phase portrait as $\gamma$ decreases, including the bifurcations at which the coexistence equilibrium loses stability and the regime in which almost all solutions collapse to $(0, 0)$; those conclusions depend on additional properties of $f$ in the source and are not part of this statement.

## Depends on

None.

## Proof depends on

- [Poincaré–Bendixson theorem](../../../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/poincare-bendixson.md)
- [Lyapunov's direct method and Lyapunov's instability theorem](../../../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Prey with a strong Allee effect and linear predation; equilibria and boundary dynamics.
2. Predator extinction for gamma > 1, the limits on the prey axis and the stable manifold of the threshold saddle.
3. Linearization at the positive equilibrium for theta < gamma < 1.

## Sources

- [E. D. Conway and J. A. Smoller, *Global analysis of a system of predator-prey equations*, SIAM J. Appl. Math. 46 (1986), 630-642](https://doi.org/10.1137/0146043)
