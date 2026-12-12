# Compose Linear Evaluation value

For an internal ring `R` in a braided Cartesian category, suppose `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X`, `N.X`, `N.X ⊗ N.X`, `R ⊗ N.X` are closed and the defining equalizers for `(M,N)` and
`(N,P)` exist. The value of `composeLinearEvaluation f g` at `x : T ⟶ M.X`, `a : T ⟶ A` is
`evaluationPoints N P (evaluationPoints M N x (a ≫ f)) (a ≫ g)`.
