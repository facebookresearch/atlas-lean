# Representable Colimit Presentation ι hom

On a subcanonical site, for `X : Sheaf J (Type (max w v))`, the underlying presheaf
morphism of the presentation leg at `j` is the component at `j.unop.obj.unop` of
`J.uliftYonedaCompSheafToPresheaf` followed by the Yoneda cocone leg
`(Functor.Elements.uliftYonedaCocone X.obj).ι.app j`.
