# May-Leonard theorem on global dynamics and heteroclinic cycles in symmetric three-species competition

In symmetric three-species Lotka–Volterra competition, the quantity x1x2x3/(x1+x2+x3)³ is monotone along orbits; this forces convergence to the symmetric coexistence state when α+β < 2 and, off the diagonal, to the boundary when α+β > 2.

Let $\dot x_1 = x_1(1 - x_1 - \alpha x_2 - \beta x_3)$, $\dot x_2 = x_2(1 - \beta x_1 - x_2 - \alpha x_3)$, $\dot x_3 = x_3(1 - \alpha x_1 - \beta x_2 - x_3)$ on $\mathbb{R}^3_+$ with $\alpha, \beta > 0$. Write $S = x_1 + x_2 + x_3$, $Q = x_1x_2 + x_2x_3 + x_3x_1$ and $P = x_1x_2x_3$; the symmetric interior equilibrium is $x^* = (1, 1, 1)/(1 + \alpha + \beta)$, the only interior equilibrium unless $\alpha = \beta = 1$, when every point of the simplex $S = 1$ is an equilibrium.

**Theorem (May and Leonard, 1975).** Along every solution in $(0, \infty)^3$,

$$
\frac{d}{dt}\ln\frac{P}{S^3} = (2 - \alpha - \beta)\,\frac{S^2 - 3Q}{S}, \qquad S^2 - 3Q = \tfrac12\sum_{i<j}(x_i - x_j)^2 \ge 0.
$$

Consequently: (i) if $\alpha + \beta < 2$, every solution with $x(0) \in (0, \infty)^3$ converges to $x^*$; (ii) if $\alpha + \beta > 2$, every solution with $x(0) \in (0, \infty)^3$ off the diagonal $x_1 = x_2 = x_3$ has its omega-limit set in the boundary of $\mathbb{R}^3_+$, and when moreover $\alpha < 1 < \beta$ (cyclic dominance) the boundary contains a heteroclinic cycle through the three single-species equilibria, around which such solutions cycle with ever longer sojourns; (iii) if $\alpha + \beta = 2$, $P/S^3$ is a first integral.

## Depends on

None.

## Proof depends on

- [LaSalle's invariance principle](../../../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)
- [Lyapunov's direct method and Lyapunov's instability theorem](../../../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The symmetric three-species competition system, its equilibria, boundedness and the persistence of the total S away from zero.
2. The identity for the logarithmic derivative of P/S^3 and its sign.
3. Global convergence for alpha + beta < 2 and convergence to the boundary for alpha + beta > 2 by LaSalle's principle; the boundary heteroclinic cycle under cyclic dominance.

## Sources

- [R. M. May and W. J. Leonard, *Nonlinear aspects of competition between three species*, SIAM J. Appl. Math. 29 (1975), 243-253](https://doi.org/10.1137/0129022)
