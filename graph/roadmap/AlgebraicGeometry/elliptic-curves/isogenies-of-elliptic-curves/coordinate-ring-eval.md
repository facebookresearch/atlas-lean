# Evaluation at a point over a field extension

For a Weierstrass curve `W` over a field `F`,
a field `L` over `F` and a nonzero point `Q` of `W` over `L`, that is, a nonsingular affine point
`(f, g)` with `f, g ∈ L`, the `F`-algebra map from the coordinate ring `F[W]` of `W` to `L` sending
`x` to `f` and `y` to `g` (Mathlib's `AdjoinRoot.liftAlgHom`). It generalizes
`WeierstrassCurve.Affine.pointHom`, which is stated for a point over the function field of `W`, to
a point over any field over `F`.
