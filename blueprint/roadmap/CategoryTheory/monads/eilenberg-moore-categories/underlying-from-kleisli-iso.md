# Underlying From Kleisli Iso

The natural isomorphism `Λ.underlyingKleisliFunctor ⋙ Kleisli.Adjunction.fromKleisli T ≅
Kleisli.Adjunction.fromKleisli Λ.liftMonadToCoalgebra ⋙ G.forget` of functors
`Kleisli Λ.liftMonadToCoalgebra ⥤ C`. Its components and their inverses are the identities of
the objects `T A`.
