# Underlying Kleisli Functor

The functor from the Kleisli category of `Λ.liftMonadToCoalgebra` to the Kleisli category of
`T` that forgets the coalgebra structures: it sends `(A, c)` to `A` and a Kleisli morphism, a
coalgebra morphism `f : (A, c_A) ⟶ (T B, T c_B ≫ Λ_B)`, to its underlying arrow
`f.f : A ⟶ T B`.
