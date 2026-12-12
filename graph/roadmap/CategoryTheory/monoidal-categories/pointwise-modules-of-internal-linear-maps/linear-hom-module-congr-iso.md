# Linear Hom Module Congr Iso

In a braided Cartesian category with a commutative internal ring `R`, suppose `M.X`,
`M.X ⊗ M.X`, `R ⊗ M.X`, `M'.X`, `M'.X ⊗ M'.X`, `R ⊗ M'.X` are closed and the defining equalizers for
`(M,N)`, `(M',N)` and `(M',N')` exist. Simultaneous isomorphisms `e : M ≅ M'`, `d : N ≅ N'` give an
isomorphism between the pointwise Hom modules. Its forward carrier is
`precomp e.inv N ≫ postcomp d.hom` and its inverse carrier is `postcomp d.inv ≫ precomp e.hom N`,
the two directions of `linearHomCongrIso e d`.
