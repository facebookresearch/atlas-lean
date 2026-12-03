# Inversion is conformal

For `r ≠ 0`, Mathlib's inversion `EuclideanGeometry.inversion a r`
in the sphere of centre `a` and radius `r` is conformal at every point `x ≠ a`; its derivative there
is the positive multiple `(r / dist x a)²` of a reflection
(`EuclideanGeometry.hasFDerivAt_inversion`).
