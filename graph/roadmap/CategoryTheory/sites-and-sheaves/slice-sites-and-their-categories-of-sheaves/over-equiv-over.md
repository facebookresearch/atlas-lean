# Over Equiv Over

For a sheaf `A : Sheaf J (Type w)` with a representation `e : A.obj.RepresentableBy X`, the
equivalence `Over A ≌ Sheaf (J.over X) (Type w)`: the composite of `overEquivElements A` with the
equivalence of sheaf categories induced by `e.elementsOpEquivalence`. Its functor sends `M` to the
sheaf whose value at `f : Y ⟶ X` is the fiber `{x : M.left.obj.obj (op Y) // M.hom.hom.app _ x =
e.homEquiv f}`.
