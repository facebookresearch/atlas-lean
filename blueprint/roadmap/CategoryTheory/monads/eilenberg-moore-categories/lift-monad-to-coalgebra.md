# Lift Monad To Coalgebra

The monad on `G.Coalgebra` lifting `T` along `Λ`. Its endofunctor is
`Λ.liftFunctorToCoalgebra`, sending `(A, c)` to `(T A, T c ≫ Λ_A)` and `f` to `T f`; its unit
`Λ.liftUnit` and multiplication `Λ.liftMultiplication` have underlying components `η_A` and
`μ_A`.
