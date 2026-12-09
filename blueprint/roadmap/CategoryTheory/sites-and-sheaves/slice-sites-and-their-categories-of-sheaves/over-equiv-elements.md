# Over Equiv Elements

For a sheaf `A : Sheaf J (Type w)`, the equivalence
`Over A ≌ Sheaf (J.elements A.obj) (Type w)`. Its functor sends `M` to the sheaf of fibers
`op (op (X, a)) ↦ {x : M.left.obj.obj X // M.hom.hom.app X x = a}`, and its inverse sends `F` to
the total sheaf `X ↦ Σ a : A.obj.obj X, F.obj.obj (op (op (X, a)))` over `A` by the first
projection. Its unit and counit have the underlying components of the presheaf-level equivalence
`Functor.Elements.overEquivPresheaf A.obj`.
