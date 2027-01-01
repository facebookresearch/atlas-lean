# Geometrically reduced morphisms

A morphism of schemes $f:X\to S$ is **geometrically reduced** if the scheme
$X\times_S\operatorname{Spec}K$ is [reduced](../../schemes-affine-schemes-and-stalks/reduced-schemes/statement.md)
for every field $K$ and every morphism $\operatorname{Spec}K\to S$. Over the spectrum
of a field $k$ this means testing every extension $K/k$, including $k$ itself.

## Sources

- Mathlib, [AlgebraicGeometry.GeometricallyReduced](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Geometrically/Reduced.lean#L44-L45)
  and [AlgebraicGeometry.geometrically](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Geometrically/Basic.lean#L46-L49).
