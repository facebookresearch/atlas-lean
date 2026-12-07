# Iterated Equiv

For presheaves `A B : Cᵒᵖ ⥤ Type w` and `p : B ⟶ A`, the equivalence between `B.Elementsᵒᵖ`
and the site of elements of the presheaf of fibers `(overEquivPresheaf A).functor.obj (Over.mk p)`
on `A.Elementsᵒᵖ`. Its functor sends `b ∈ B(X)` to the element `⟨b, rfl⟩` of the fiber over
`(X, p.app X b)`, and an arrow to its image under `(NatTrans.mapElements p).op`; its inverse sends
an element `x` of the fiber over `(X, a)` to `x.1 ∈ B(X)`. Its unit is the identity and its
counit has identity underlying arrows.
