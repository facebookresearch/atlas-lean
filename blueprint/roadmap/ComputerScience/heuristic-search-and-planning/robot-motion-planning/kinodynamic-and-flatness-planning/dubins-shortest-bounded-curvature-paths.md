# Dubins shortest bounded-curvature paths

Between any two oriented planar poses $(x_0, y_0, \theta_0)$ and $(x_1, y_1, \theta_1)$ in $\mathrm{SE}(2)$, a minimum-length forward-only $C^1$ curve of curvature bounded by $\kappa_{\max} = 1/\rho > 0$ always exists and belongs to one of six canonical three-segment motion primitives ($LSL, RSR, LSR, RSL, RLR, LRL$).

Consider the unit-speed forward-only **Dubins car** on $\mathrm{SE}(2)$ with minimum turning radius $\rho > 0$:

$$
\dot x = \cos\theta, \qquad \dot y = \sin\theta, \qquad \dot\theta = u \in \left[-\frac{1}{\rho},\, \frac{1}{\rho}\right],
$$

where $u$ is measurable and $u = +1/\rho$, $u = -1/\rho$, and $u = 0$ generate left circular arcs ($L$), right circular arcs ($R$), and straight segments ($S$), respectively.

**Theorem (Dubins, 1957).** For every pair of initial and terminal poses $q_0, q_1 \in \mathrm{SE}(2)$, there exists a minimum-length admissible trajectory from $q_0$ to $q_1$. Moreover, every shortest path (allowing zero-length degenerate subsegments) is a concatenation of at most three elementary segments belonging to one of the six canonical families:

$$
\{LSL,\; RSR,\; LSR,\; RSL,\; RLR,\; LRL\},
$$

where in any $CCC$ path ($RLR$ or $LRL$) the middle circular arc sweeps an angle strictly greater than $\pi$.

## Proof route

Existence of a length-minimizing curve follows from compactness of bounded-curvature $C^1$ curves in the $C^1$ topology (Arzelà–Ascoli). By the Pontryagin maximum principle on $\mathrm{SE}(2)$ with costate $\lambda = (\lambda_x, \lambda_y, \lambda_\theta)$ satisfying $\dot\lambda_x = 0$, $\dot\lambda_y = 0$, and $\dot\lambda_\theta = \lambda_x \sin\theta - \lambda_y \cos\theta$, the Hamiltonian is affine in $u \in [-1/\rho, 1/\rho]$ with switching function $\lambda_\theta$. Along any singular arc ($\lambda_\theta \equiv 0$) one has $\dot\lambda_\theta = 0$, forcing constant heading ($S$); along nonsingular arcs $u = \pm 1/\rho$ ($L$ or $R$). Geometric optimality eliminates $CSCS$, $CCCS$, and $CCC$ paths whose middle arc has angle $\le \pi$, leaving the six families (Dubins 1957; LaValle 2006, Chapter 15).

## Depends on

- [Nonholonomic unicycle kinematics is globally controllable](../../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/the-unicycle-satisfies-the-lie-algebra-rank-condition-and-is-controllable.md)

## Proof depends on

- [Nonholonomic unicycle kinematics is globally controllable](../../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/the-unicycle-satisfies-the-lie-algebra-rank-condition-and-is-controllable.md)

## Sources

- L. E. Dubins, *On Curves of Minimal Length with a Constraint on Average Curvature, and with Prescribed Initial and Terminal Positions and Tangents*, American Journal of Mathematics 79(3) (1957), 497–516, [doi:10.2307/2372560](https://doi.org/10.2307/2372560), characterization of minimal-length bounded-curvature curves.
- S. M. LaValle, *Planning Algorithms*, Cambridge University Press, 2006, [doi:10.1017/CBO9780511546877](https://doi.org/10.1017/CBO9780511546877), Chapter 15 (System Theory and Analytical Techniques), Dubins curves.
