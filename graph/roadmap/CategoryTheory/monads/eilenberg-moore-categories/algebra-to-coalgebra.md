# Algebra To Coalgebra

The functor from algebras of the lifted monad `Λ.liftMonadToCoalgebra` to coalgebras of the
lifted comonad `Λ.liftComonadToAlgebra`. An algebra of the lifted monad is a `G`-coalgebra
`(A, c)` with a `T`-algebra structure `a : T A ⟶ A` that is a coalgebra morphism
`(T A, T c ≫ Λ_A) ⟶ (A, c)`. It goes to the `T`-algebra `(A, a)` with the coaction `c`, which is
an algebra morphism `(A, a) ⟶ (G A, Λ_A ≫ G a)`. A morphism goes to the morphism with the same
underlying map.
