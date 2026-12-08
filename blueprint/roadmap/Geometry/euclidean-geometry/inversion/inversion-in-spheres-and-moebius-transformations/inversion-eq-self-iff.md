# Fixed points of an inversion

For `0 < r` and `x ≠ a`, Mathlib's inversion
`EuclideanGeometry.inversion a r` fixes `x` exactly when `x` lies on the sphere of centre `a` and
radius `r`; one direction is Mathlib's `EuclideanGeometry.inversion_of_mem_sphere`.
