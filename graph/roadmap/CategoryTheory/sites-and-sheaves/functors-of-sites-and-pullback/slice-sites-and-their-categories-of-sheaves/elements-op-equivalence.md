# Elements Op Equivalence

For a representation `e : A.RepresentableBy X` of `A : Cᵒᵖ ⥤ Type w`, the equivalence
`A.Elementsᵒᵖ ≌ Over X`. Its functor sends an element `a ∈ A(Y)` to `e.homEquiv.symm a : Y ⟶ X`
and an arrow to its underlying arrow of `C`; its inverse sends `f : Y ⟶ X` to the element
`e.homEquiv f ∈ A(Y)` and an arrow `g` over `X` to `g.left`. Its unit and counit have identity
underlying arrows.
