# Over Equiv Presheaf

For a presheaf `A : Cᵒᵖ ⥤ Type w`, the equivalence `Over A ≌ (A.Elementsᵒᵖᵒᵖ ⥤ Type w)`
between the slice over `A` and the presheaves on `A.Elementsᵒᵖ`. Its functor sends `M` to the
presheaf `unopUnop _ ⋙ fiber M`, `op (op (X, a)) ↦ {x : M.left.obj X // M.hom.app X x = a}`, and
its inverse sends `F` to `(totalFunctor A).obj (opOp _ ⋙ F)`,
`X ↦ Σ a : A.obj X, F.obj (op (op (X, a)))`, over `A` by the first projection. Its unit has the
components `isoTotalFiber M` and its counit at `F` is `fiberTotalIso (opOp _ ⋙ F)` whiskered by
`unopUnop _`.
