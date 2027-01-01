# Matrix Scalar Fst

Let `A` be a possibly nonunital complex star algebra: a possibly nonunital star semiring with a
complex module structure compatible with multiplication on both sides and with the star. Every
possibly nonunital complex C*-algebra is a special case. Let `ι` be a finite index type.
Scalar-coordinate projection out of the unitization of a matrix algebra: the
`Unitization.fstStarAlgHom` projection at the matrix coefficient algebra, bundled directly from
`Unitization.fstHom`. Stating `Unitization.fstStarAlgHom (CStarMatrix ι ι A)` requires a
`NonUnitalCStarAlgebra (CStarMatrix ..)` instance, which a general complex star algebra `A` does not
provide; even for a C*-algebra `A`, its Mathlib construction needs a `PartialOrder` and
`StarOrderedRing` on `A` (the canonical spectral order) together with nondefault transparency to
reconcile the projected instances with the direct matrix instances. Naming the bundled hom here pins
that elaboration once: the scalar squares in this file and on projection `K0` are stated against
this hom, and its action is first projection by `matrixScalarFst_apply`.
