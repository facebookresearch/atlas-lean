# Cushing-Levarge-Chitnis-Henson global dynamics of Leslie-Gower discrete competition

Every orbit of the Leslie–Gower competition map converges to an equilibrium, and the outcome—exclusion, stable coexistence or bistability—is decided by invasion criteria exactly as in Lotka–Volterra competition.

Let $x_{t+1} = b_1x_t/(1 + c_{11}x_t + c_{12}y_t)$, $y_{t+1} = b_2y_t/(1 + c_{21}x_t + c_{22}y_t)$ on $\mathbb{R}^2_+$ with $b_i > 1$ and $c_{ij} > 0$, and set $K_i = (b_i - 1)/c_{ii}$, the carrying capacities.

**Theorem (Cushing, Levarge, Chitnis and Henson, 2004).** Every orbit converges to a fixed point, and for orbits with $x_0, y_0 > 0$: if $c_{21}K_1 > b_2 - 1$ and $c_{12}K_2 < b_1 - 1$ species 1 wins; symmetrically species 2 wins; if both $c_{21}K_1 < b_2 - 1$ and $c_{12}K_2 < b_1 - 1$ the positive fixed point is globally attracting; if both reverse inequalities hold the outcome is bistable, with a separatrix dividing the basins of the two exclusion states:

$$
\lim_{t \to \infty}(x_t, y_t) \in \{(K_1, 0), (0, K_2), (x^*, y^*)\}.
$$

No nontrivial periodic orbits exist; the map is planar competitive.

## Depends on

None.

## Proof depends on

- [Global convergence of the autonomous Beverton–Holt equation](../../../../../Biology/population-dynamics/logistic-growth-equation/tendsto-orbit-const.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The Leslie–Gower model and its fixed points.
2. Monotonicity of the planar competitive map and absence of cycles.
3. Classification of outcomes by invasion inequalities at the semitrivial fixed points.

## Sources

- [J. M. Cushing, S. Levarge, N. Chitnis and S. M. Henson, *Some discrete competition models and the competitive exclusion principle*, J. Difference Equ. Appl. 10 (2004), 1139-1151](https://doi.org/10.1080/10236190410001652739)
