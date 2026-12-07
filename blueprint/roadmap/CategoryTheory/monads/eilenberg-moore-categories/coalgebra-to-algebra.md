# Coalgebra To Algebra

The functor from coalgebras of the lifted comonad `Λ.liftComonadToAlgebra` to algebras of the
lifted monad `Λ.liftMonadToCoalgebra`. A coalgebra of the lifted comonad is a `T`-algebra `(A, a)`
with a `G`-coalgebra structure `c : A ⟶ G A` that is an algebra morphism
`(A, a) ⟶ (G A, Λ_A ≫ G a)`. It goes to the `G`-coalgebra `(A, c)` with the action `a`, which is a
coalgebra morphism `(T A, T c ≫ Λ_A) ⟶ (A, c)`. A morphism goes to the morphism with the same
underlying map.
