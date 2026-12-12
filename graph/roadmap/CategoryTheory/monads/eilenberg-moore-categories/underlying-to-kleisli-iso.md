# Underlying To Kleisli Iso

The natural isomorphism `G.forget ⋙ Kleisli.Adjunction.toKleisli T ≅
Kleisli.Adjunction.toKleisli Λ.liftMonadToCoalgebra ⋙ Λ.underlyingKleisliFunctor` of functors
`G.Coalgebra ⥤ Kleisli T`. Its components and their inverses are identity morphisms of the
Kleisli category of `T`, whose underlying arrows are the units `η_A : A ⟶ T A`.
