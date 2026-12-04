# Lift Comonad To Algebra

The comonad on `T.Algebra` lifting `G` along `Λ`. Its endofunctor is
`Λ.liftFunctorToAlgebra`, sending `(A, a)` to `(G A, Λ_A ≫ G a)` and `f` to `G f`; its counit
`Λ.liftCounit` and comultiplication `Λ.liftComultiplication` have underlying components `ε_A`
and `δ_A`.
