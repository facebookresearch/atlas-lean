# Lift Op

For a presheaf `A : Cᵒᵖ ⥤ Type w`, an object `U` of `A.Elementsᵒᵖ` and an arrow
`f : Y ⟶ U.unop.obj.unop` of `C`, the arrow `op (A.elementsMk (op Y) (A.map f.op U.unop.val)) ⟶ U`
of `A.Elementsᵒᵖ` whose underlying arrow of `C` is `f`.
