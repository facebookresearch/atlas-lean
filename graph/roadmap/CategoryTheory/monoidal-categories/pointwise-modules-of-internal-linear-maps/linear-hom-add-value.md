# Linear Hom Add value

For internal `R`-modules `M,N` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M N` and `lawRhs M N`, the addition classifier
evaluates a pair `q : T ⟶ linearHom M N ⊗ linearHom M N` to the sum of the evaluations of `q ≫ fst`
and `q ≫ snd`, at the same vector `x : T ⟶ M.X`.
