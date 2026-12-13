# Underlying Cokleisli Functor

The functor from the co-Kleisli category of `Λ.liftComonadToAlgebra` to the co-Kleisli
category of `G` that forgets the algebra structures: it sends `(A, a)` to `A` and a co-Kleisli
morphism, an algebra morphism `f : (G A, Λ_A ≫ G a_A) ⟶ (B, a_B)`, to its underlying arrow
`f.f : G A ⟶ B`.
