# Linear Hom Module Postcomp

In a braided Cartesian category with a commutative internal ring `R`, suppose `M.X`,
`M.X ⊗ M.X`, `R ⊗ M.X` are closed and the defining equalizers for `(M,N)` and `(M,P)` exist.
Postcomposition by `f : N ⟶ P` is an internal linear map
`linearHomModule M N ⟶ linearHomModule M P`. Its carrier is the original equalizer arrow
`postcomp f`, so evaluation sends `v,d` to `evaluationPoints M N v d ≫ f.hom`.
