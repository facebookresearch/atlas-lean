# Linear Hom Composition value

For an internal ring `R` in a braided Cartesian category, suppose `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X`, `N.X`, `N.X ⊗ N.X`, `R ⊗ N.X` are closed and the defining equalizers for `(M,N)`,
`(N,P)` and `(M,P)` exist. For `q : T ⟶ linearHom M N ⊗ linearHom N P` and `x : T ⟶ M.X`,
evaluation of `q ≫ linearHomComposition M N P` is evaluation by `q ≫ snd` after `q ≫ fst`.
