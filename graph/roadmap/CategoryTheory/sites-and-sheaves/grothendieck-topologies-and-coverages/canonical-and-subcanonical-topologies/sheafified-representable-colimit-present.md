# Sheafified Representable Colimit Presentation

With `HasWeakSheafify J (Type (max w v))`, the opposite category of elements
of `X.obj` presents `X` by the diagram
`(Functor.Elements.π X.obj).leftOp ⋙ uliftYoneda ⋙ presheafToSheaf J`.
Its leg at `j` is `(presheafToSheaf J).map (uliftYonedaEquiv.symm j.unop.val)`
followed by `(sheafificationNatIso J).inv.app X`, the sheafification counit
at `X`. No subcanonicity is required.
