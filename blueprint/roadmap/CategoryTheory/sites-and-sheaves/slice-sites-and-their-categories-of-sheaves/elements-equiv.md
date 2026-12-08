# Elements Equiv

For a presheaf `A : Cᵒᵖ ⥤ Type w` and `U : A.Elementsᵒᵖ`, the order isomorphism between
sieves on `U` in `A.Elementsᵒᵖ` and sieves on `U.unop.obj.unop` in `C`. It sends `S` to
`S.functorPushforward (Functor.Elements.π A).leftOp`, and its inverse sends `R` to
`R.functorPullback (Functor.Elements.π A).leftOp`.
