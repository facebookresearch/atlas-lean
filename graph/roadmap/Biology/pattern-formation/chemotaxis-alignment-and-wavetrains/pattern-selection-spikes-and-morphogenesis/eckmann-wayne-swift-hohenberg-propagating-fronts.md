# Eckmann-Wayne theorem on propagating fronts invading the unstable state in the Swift-Hohenberg equation

Slightly above onset, the Swift–Hohenberg equation has modulated fronts that invade the unstable homogeneous state and leave behind a periodic roll pattern, constructed by a centre-manifold reduction of the comoving spatial dynamics.

Let $0 < \varepsilon \le 1$ and consider $\partial_t u = -(1 + \partial_x^2)^2 u + \varepsilon^2 u - u^3$ on $\mathbb{R}$. A modulated front of speed $c > 0$ is a solution $u(t, x) = U(x - ct, x)$ with $U(\xi, y)$ $2\pi$-periodic in $y$, $U(\xi, \cdot) \to 0$ as $\xi \to +\infty$ and $U(\xi, \cdot)$ converging to a stationary roll solution as $\xi \to -\infty$. In Ginzburg–Landau variables the front speed is $c = \varepsilon\gamma$, and the Ginzburg–Landau equation $\partial_T A = 4\partial_X^2 A + A - 3\lvert A\rvert^2 A$ has monotone fronts for every $\gamma \ge 4$.

**Theorem (Eckmann–Wayne 1991).** Under the hypotheses above, for every $\gamma > 4$ there is $\varepsilon_0(\gamma) > 0$ such that for $0 < \varepsilon < \varepsilon_0(\gamma)$ there exists a modulated front of the Swift–Hohenberg equation with speed $c = \varepsilon\gamma$, whose envelope satisfies

$$
\sup_{\xi, y} \left\lvert U(\xi, y) - 2\varepsilon \operatorname{Re}\left( A_\gamma(\varepsilon\xi) e^{iy} \right) \right\rvert = O(\varepsilon^2) \qquad (\varepsilon \to 0),
$$

where $A_\gamma$ is a Ginzburg–Landau front profile of speed $\gamma$ (suitably phase-adjusted).

## Depends on

None.

## Proof depends on

- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Spatial-dynamics formulation of the front problem in the comoving frame
2. Centre-manifold reduction near onset and comparison with the Ginzburg–Landau front ODE
3. Persistence of transverse heteroclinic connections under higher-order terms

## Sources

- [J.-P. Eckmann and C. E. Wayne, *Propagating fronts and the center manifold theorem*, Comm. Math. Phys. 136 (1991), 285-307](https://doi.org/10.1007/BF02100026)
