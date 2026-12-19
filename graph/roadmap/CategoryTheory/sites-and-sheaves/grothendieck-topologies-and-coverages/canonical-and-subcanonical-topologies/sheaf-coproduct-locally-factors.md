# Sheaf coproduct ι locally factors

On a subcanonical site, sections of a coproduct of sheaves valued in
`Type (max u v w)` locally factor through one summand when its indexing type
satisfies `Small.{max u v w} ι`. Explicitly, for `x : y(V) ⟶ ∐ U`, there is a
`J`-covering sieve `R` such that each `g : W ⟶ V` in `R` admits `i` and
`y : y(W) ⟶ U i` with `y(g) ≫ x = y ≫ Sigma.ι U i`. Here `y(-)` is the
universe-raised sheaf Yoneda functor. No `HasSheafify` instance is required.
