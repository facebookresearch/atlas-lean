# Comp eval At

Evaluating a generalized element `f : T ⟶ (ihom X).obj R` at the global element `p` is
`lift (toUnit T ≫ p) (𝟙 T) ≫ uncurry f`, the value of `uncurry f` at `p` with parameters `T`.
