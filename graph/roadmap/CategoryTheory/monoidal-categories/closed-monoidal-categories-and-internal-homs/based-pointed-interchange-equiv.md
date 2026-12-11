# Based Pointed Interchange Equiv

For individually closed `A`, `D`, `P`, and a chosen
`e : P ≅ 𝟙_ C`, the based families `γ : D ⟶ [A, X]` with
`z ≫ γ = e.hom ≫ curry' f` are equivalent to families `V : A ⟶ [D, X]`
with `V ≫ (pre z).app X ≫ (pointedIhomIso e).hom.app X = f`.
The equivalence is uncurry, inverse braiding, then curry; the reverse
map uses the inverse bijection. The supplied `z : P ⟶ D` is arbitrary.
