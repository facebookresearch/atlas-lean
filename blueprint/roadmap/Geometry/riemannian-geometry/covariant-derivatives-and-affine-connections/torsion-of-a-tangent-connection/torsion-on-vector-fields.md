# Evaluating torsion on two fields

Let $M$ be a $C^2$ manifold with model with corners $I$ on a complete finite-dimensional normed space over a complete nontrivially normed field. Fix a covariant derivative $\nabla$ on $TM$. If $X,Y$ are tangent vector fields on $M$ and both are differentiable as sections at $x\in M$, then

$$
T_x(X(x),Y(x))=(\nabla_XY)(x)-(\nabla_YX)(x)-[X,Y]_x.
$$

In the first term the direction is $X(x)$ and the field being differentiated is $Y$; the second term exchanges those roles. The bracket uses the original order $X,Y$. The differentiability assumptions are exactly what allow the field expression defining the bilinear map to be evaluated on these particular representatives. Neither field needs to be differentiable at every point.

## Sources

- Mathlib, [`CovariantDerivative.torsion_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/Torsion.lean#L121 "CovariantDerivative.torsion_apply").
- Tau Ceti, [*Riemannian Geometry*, §1.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/RiemannianGeometry/README.md#L1066-L1069), for an occurrence of this evaluation in the Ricci identity.
