# Ludwig-Jones-Holling spruce budworm hysteresis and fold bifurcations

The spruce budworm equation has a cusp-shaped parameter region with three positive equilibria, bounded by two saddle-node curves meeting at a cusp; slow forest change across both folds produces hysteresis.

Let $u' = ru\Bigl(1 - \dfrac{u}{q}\Bigr) - \dfrac{u^2}{1 + u^2}$ with $r, q > 0$ (the dimensionless budworm model). Positive equilibria solve $r(1 - u/q) = u/(1 + u^2)$, and an equilibrium is a fold (double root) when, in addition, $-r/q = (1 - u^2)/(1 + u^2)^2$.

**Theorem (Ludwig, Jones and Holling, 1978).** The fold curve in the $(q, r)$ plane is parametrized by the location $u > 1$ of the double equilibrium:

$$
r(u) = \frac{2u^3}{(1 + u^2)^2}, \qquad q(u) = \frac{2u^3}{u^2 - 1}, \qquad u > 1.
$$

The arcs $u \in (1, \sqrt3)$ and $u \in (\sqrt3, \infty)$ are the two saddle-node branches, meeting at the cusp $u = \sqrt3$, $(q, r) = (3\sqrt3, 3\sqrt3/8)$, where $q(u)$ attains its minimum. For $q > 3\sqrt3$ and $r$ strictly between the two branch values there are exactly three positive equilibria (refuge, threshold, outbreak); outside the closed region there is one. If $(q, r)$ moves slowly along a path crossing both fold arcs, the population jumps from the refuge to the outbreak branch at one fold and back at the other, producing hysteresis.

## Depends on

None.

## Proof depends on

- [Implicit function theorem](../../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)
- [Lyapunov's direct method and Lyapunov's instability theorem](../../../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The budworm model and its equilibrium and tangency equations.
2. Solving for the fold curve, its two arcs and the cusp point.
3. Stability of the branches and the slow–fast hysteresis cycle across both folds.

## Sources

- [D. Ludwig, D. D. Jones and C. S. Holling, *Qualitative analysis of insect outbreak systems: the spruce budworm and forest*, J. Anim. Ecol. 47 (1978), 315-332](https://doi.org/10.2307/3939)
