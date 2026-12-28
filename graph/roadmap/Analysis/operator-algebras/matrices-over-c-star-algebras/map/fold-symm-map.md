# Fold symm map

Let `R`, `T` be semirings whose stars are involutions reversing products, each with an
`S`-action compatible with multiplication on both sides. Let `ι` be a finite index type with
decidable equality. Let `f` be a unital ring homomorphism `R → T` commuting with star. For
`v : ι → R`, `w : ι → T` and `z : R`. Assume `∀ i j : ι, star (v i) * v j = if i = j then 1 else
0`, `(∑ i : ι, v i * star (v i)) = 1` and `∀ i : ι, w i = f (v i)`; the two relations for `w`
follow. Every inverse matrix entry is the coefficient image of the source sandwich entry. The case
of an `S`-star-algebra hom `f : R →⋆ₐ[S] T` between star `S`-algebras over a commutative semiring
`S`, with the relations for `w` supplied separately, is a special case.
