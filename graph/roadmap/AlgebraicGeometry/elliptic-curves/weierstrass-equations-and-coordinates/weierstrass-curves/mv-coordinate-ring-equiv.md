# The two affine coordinate rings of a Weierstrass curve are isomorphic

The `F`-algebra
isomorphism `F[x, y] / (f_W) ≅ F[X][Y] / (f_W)` (`WeierstrassCurve.MvCoordinateRing` and
Mathlib's `WeierstrassCurve.Affine.CoordinateRing`) induced by `x ↦ X`, `y ↦ Y`, that is, by the
inverse of `Polynomial.Bivariate.equivMvPolynomial F`.
