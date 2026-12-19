# To Monad

The monad with functor `M.functor`, unit `M.unit`, and multiplication
`μ.app X = inv (M.unit.app (M.functor.obj X))`.
