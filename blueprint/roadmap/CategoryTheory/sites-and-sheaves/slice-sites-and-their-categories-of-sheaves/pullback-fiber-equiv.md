# Pullback Fiber Equiv

For `a : D ⟶ A` in `Sheaf J (Type w)`, `M : Over A` and an element `U = (X, d)` of `D.obj`,
the bijection between the fiber of `pullback.snd M.hom a` over `(X, d)` and the fiber of `M.hom`
over `(X, a.hom.app X d)`. It sends `z` to `(pullback.fst M.hom a).hom.app X z`; its inverse sends
`m` to the point `(pullbackObjEquiv M.hom a X).symm ⟨(m, d), _⟩` of the pullback, whose first and
second projections are `m` and `d`.
