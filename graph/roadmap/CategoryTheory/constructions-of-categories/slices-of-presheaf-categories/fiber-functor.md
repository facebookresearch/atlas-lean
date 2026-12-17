# Fiber Functor

For `A : C ⥤ Type w`, the functor `Over A ⥤ (A.Elements ⥤ Type w)` sending `M` to
`fiber M` and `φ : M ⟶ M'` to the transformation whose component at `(X, a)` is
`x ↦ φ.left.app X x`.
