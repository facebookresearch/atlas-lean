# Geometrically connected morphisms

A morphism of schemes $f:X\to S$ is **geometrically connected** if for every field $K$
and every morphism $\operatorname{Spec}K\to S$, the space underlying
$X\times_S\operatorname{Spec}K$ is nonempty and has no partition into two nonempty
open subsets. Over $S=\operatorname{Spec}k$ for a field $k$, the tests range over all
field extensions $K/k$, including $k$ itself.

## Sources

- Mathlib, [AlgebraicGeometry.GeometricallyConnected](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Geometrically/Connected.lean#L39-L40),
  [AlgebraicGeometry.geometrically](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Geometrically/Basic.lean#L46-L49)
  and [ConnectedSpace](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Connected/Basic.lean#L697-L707).
