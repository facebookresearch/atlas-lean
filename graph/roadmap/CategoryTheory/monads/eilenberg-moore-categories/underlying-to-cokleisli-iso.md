# Underlying To Cokleisli Iso

The natural isomorphism `T.forget ⋙ Cokleisli.Adjunction.toCokleisli G ≅
Cokleisli.Adjunction.toCokleisli Λ.liftComonadToAlgebra ⋙ Λ.underlyingCokleisliFunctor` of
functors `T.Algebra ⥤ Cokleisli G`. Its components and their inverses are identity morphisms of the
co-Kleisli category of `G`, whose underlying arrows are the counits `ε_A : G A ⟶ A`.
