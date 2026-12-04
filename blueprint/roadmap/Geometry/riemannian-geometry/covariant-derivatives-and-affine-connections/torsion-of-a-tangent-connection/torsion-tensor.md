# The pointwise torsion tensor

Take a complete nontrivially normed field $k$, a complete finite-dimensional normed $k$-space $E$, and a $C^2$ manifold $M$ charted with model with corners $I$ on $E$. Let $\nabla$ be a covariant derivative on $TM$. At each $x\in M$, torsion assigns to $u\in T_xM$ a continuous linear map $v\mapsto T_x(u,v)$ from $T_xM$ to itself. The assignment in $u$ is also continuous and linear, with values in that space of linear maps.

To identify this tensor, extend $u$ and $v$ to tangent fields $X$ and $Y$ differentiable at $x$. Its value is the vector left by subtracting $[X,Y]_x$ from $(\nabla_XY-\nabla_YX)(x)$. The answer belongs to the same tangent space as the inputs and is independent of these extensions. Continuity here is in the tangent-vector arguments at a fixed point; it is not an assumption about how the connection varies with the point.

## Sources

- Mathlib, [`CovariantDerivative.torsion`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/Torsion.lean#L118 "CovariantDerivative.torsion").
- Tau Ceti, [*Riemannian Geometry*, §1.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/RiemannianGeometry/README.md#L1066-L1069): $T(X,Y)$ gives the tangent direction in a correction term.
