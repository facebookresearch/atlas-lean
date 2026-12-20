# `Ψ₂Sq` is nonzero on an elliptic curve

For an elliptic curve over a field `F`, the
polynomial `Ψ₂Sq` is nonzero. Its roots in an algebraic closure of `F` are the `x`-coordinates of
the geometric points of order two; a root in `F` need not be the `x`-coordinate of a point over
`F`. Mathlib's `WeierstrassCurve.Ψ₂Sq_ne_zero` assumes `(4 : R) ≠ 0` instead; this version uses
ellipticity, so it also covers characteristic two.
