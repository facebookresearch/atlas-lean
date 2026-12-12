# Compose Linear Family assoc

For an internal ring `R` in a braided Cartesian category, suppose the objects
`X`, `X ⊗ X`, `R ⊗ X` are closed for `X = M.X,N.X,P.X`, and the defining equalizers for `(M,N)`,
`(N,P)`, `(P,Q)`, `(M,P)`, `(N,Q)` and `(M,Q)` exist. Composition of three complete families is
associative: `composeLinearFamily (composeLinearFamily f g) h` equals
`composeLinearFamily f (composeLinearFamily g h)` for any parameter object `T`.
