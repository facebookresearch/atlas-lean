# Epi sigma Desc iff ulift Yoneda locally factors

On a subcanonical site with `HasSheafify J (Type (max u v w))`, a family
`p i : U i ⟶ X` indexed by `Small.{max u v w} ι` has an epic `Sigma.desc p`
exactly when, for every `x : y(V) ⟶ X`, there is a `J`-covering sieve `R` such
that each `g : W ⟶ V` in `R` admits `i` and `y : y(W) ⟶ U i` with
`y(g) ≫ x = y ≫ p i`. Here `y(-)` is universe-raised sheaf Yoneda.
