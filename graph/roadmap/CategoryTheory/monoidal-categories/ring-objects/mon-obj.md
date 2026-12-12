# Mon Obj

For an object `X` with a closed structure and a monoid object `R`, the pointwise monoid
object structure on `(ihom X).obj R`: Mathlib's monoid `Functor.monObjObj` transported along
`ihom X` with its finite-product monoidal structure `Functor.Monoidal.ofChosenFiniteProducts`,
with unit `ε ≫ (ihom X).map η` and multiplication `μ ≫ (ihom X).map μ`. It is a scoped instance
of `CategoryTheory.MonoidalClosed.Pointwise`.
