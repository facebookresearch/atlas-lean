# Tate Shafarevich eq tate Shafarevich Along

Mathlib's Tate-Shafarevich group `ContinuousCohomology.tateShafarevich f A n` of a Galois module
`A` over `K`, relative to a family `f` of field extensions of `K`, is the Tate-Shafarevich group
along the maps `Field.absoluteGaloisGroup.map (algebraMap K (f i))` and the identity morphisms of
the restrictions of `A`.
