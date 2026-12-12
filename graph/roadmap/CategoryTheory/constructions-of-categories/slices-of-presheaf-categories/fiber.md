# Fiber

For `A : C ⥤ Type w` and `M : Over A`, the functor `A.Elements ⥤ Type w` of fibers of `M`.
It sends an element `(X, a)` to `{x : M.left.obj X // M.hom.app X x = a}` and an arrow
`f : (X, a) ⟶ (Y, b)` to `x ↦ M.left.map f.hom x`.
