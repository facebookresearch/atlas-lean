# Sheafified Representable Colimit Presentation ι

With `HasWeakSheafify J (Type (max w v))`, the leg at `j` of the sheafified presentation
is `(presheafToSheaf J).map ((Functor.Elements.uliftYonedaCocone X.obj).ι.app j)` followed
by `(sheafificationNatIso J (Type (max w v))).inv.app X`.
