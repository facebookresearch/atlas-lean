# The automorphism of the points induced by a variable change fixing the curve

For a
Weierstrass curve `W` over a field `F` and a variable change `C = (u, r, s, t)` in the stabilizer
of `W`, that is, with `C • W = W`, the additive automorphism of the group of nonsingular
`F`-points of `W` (the point at infinity included) that fixes the point at infinity and sends a
nonsingular affine point `(x, y)` to `(u² x + r, u³ y + u² s x + t)`
(`WeierstrassCurve.stabilizerAddEquiv_some`): the additive equivalence
`WeierstrassCurve.Affine.Point.variableChangeAddEquiv` of the points of `C • W = W` with those
of `W`.
