# Fibres along a pullback by an open immersion

For a pullback square of schemes
`fst : P ⟶ X`, `snd : P ⟶ Y`, `f : X ⟶ Z`, `g : Y ⟶ Z` with `g` an open immersion, and a point
`y` of `Y`, the induced morphism from the fibre of `snd` at `y` to the fibre of `f` at `g y` is an
isomorphism. It lies over the isomorphism `Spec κ(y) ≅ Spec κ(g y)` (Mathlib's
`isPullback_fiberToSpecResidueField_of_isPullback`).
