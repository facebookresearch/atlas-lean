# Add Grp Obj

For an object `X` with a closed structure and an additive group object `R`, the pointwise
additive group object structure on `(ihom X).obj R`: Mathlib's additive group
`Functor.addGrpObjObj` transported along `ihom X` with its finite-product monoidal structure
`Functor.Monoidal.ofChosenFiniteProducts`, with zero `ε ≫ (ihom X).map ζ`, addition
`μ ≫ (ihom X).map σ` and negation `(ihom X).map ι`. It is a scoped instance of
`CategoryTheory.MonoidalClosed.Pointwise`.
