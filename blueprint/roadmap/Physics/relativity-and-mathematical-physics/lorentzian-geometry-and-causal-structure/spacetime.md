# Spacetime

Let $M$ be a smooth manifold modelled on a finite-dimensional real normed
space $E$. A spacetime structure on $M$ consists of:
* a smooth Lorentzian metric $g$ on $M$ (`LorentzianMetric`);
* a $C^\infty$ covariant derivative $\nabla$ on the tangent bundle $TM$ whose torsion vanishes
  at every point and which is compatible with $g$: for all vector fields $Y, Z$ differentiable at
  $x$ and every $v \in T_xM$, the derivative of $y \mapsto g_y(Y(y), Z(y))$ at $x$ in direction
  $v$ equals $g_x(\nabla_v Y, Z(x)) + g_x(Y(x), \nabla_v Z)$;
* a $C^\infty$ vector field $T$ with $g_x(T(x), T(x)) < 0$ at every $x$, a time orientation.

## Sources

- O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (Levi-Civita connection, time orientation).
