# Linear Hom Module Precomp

In a braided Cartesian category with a commutative internal ring `R`, suppose `M.X`,
`M.X ⊗ M.X`, `R ⊗ M.X`, `N.X`, `N.X ⊗ N.X`, `R ⊗ N.X` are closed and the defining equalizers for
`(N,P)` and `(M,P)` exist. Precomposition by `f : M ⟶ N` is an internal linear map
`linearHomModule N P ⟶ linearHomModule M P`. Its carrier is the original equalizer arrow
`precomp f P`, so evaluation sends `v,d` to evaluation of `v ≫ f.hom,d`.
