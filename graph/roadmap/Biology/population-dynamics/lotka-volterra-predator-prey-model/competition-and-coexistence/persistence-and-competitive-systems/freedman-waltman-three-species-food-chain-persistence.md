# Freedman-Waltman persistence criterion for three-species food chains

In a three-level Kolmogorov food chain whose prey–predator subsystem has a globally attracting equilibrium or limit cycle, the top predator persists exactly when its averaged growth rate on that attractor is positive.

Let $x' = x g(x) - y p(x)$, $y' = y(-r + q(x)) - z P(y)$, $z' = z(-s + Q(y))$ on $\mathbb{R}^3_+$, with $r, s > 0$, $g$ decreasing with $g(K) = 0$ for some $K > 0$, $p, q, P, Q$ continuously differentiable, vanishing at $0$ and strictly increasing. Assume the predator invades the prey equilibrium, $q(K) > r$, and the subsystem in $\{z = 0\}$ has a globally attracting positive equilibrium $(x^*, y^*)$ or limit cycle $\Gamma$ of period $\tau$.

**Theorem (Freedman and Waltman, 1977).** All three species persist (uniformly) if the invasion rate $\lambda$ of the top predator is positive, and the top predator dies out if $\lambda < 0$, where

$$
\lambda = -s + Q(y^*) \quad \text{or} \quad \lambda = -s + \frac{1}{\tau}\int_0^\tau Q\bigl(y(t)\bigr)\,dt \ \text{along } \Gamma.
$$

## Depends on

None.

## Proof depends on

- [Poincaré–Bendixson theorem](../../../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/poincare-bendixson.md)
- [LaSalle's invariance principle](../../../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The three-level Kolmogorov food chain, positivity and dissipativity.
2. The prey–predator boundary subsystem, its attractor and the invasion rate of the top predator.
3. Persistence of all species by the acyclic boundary-flow argument and extinction of the top predator when the invasion rate is negative.

## Sources

- [H. I. Freedman and P. Waltman, *Mathematical analysis of some three-species food-chain models*, Math. Biosci. 33 (1977), 257-276](https://doi.org/10.1016/0025-5564%2877%2990142-0)
