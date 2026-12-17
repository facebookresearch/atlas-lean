# Comp Ulift Yoneda Sheafified Restriction Iso

For `J.Subcanonical`, `K.Subcanonical`, `HasWeakSheafify J (Type (max v₁ v₂ w))` and
`hF : F.FullyFaithful`, restriction followed by source sheafification sends the raised
representable of `F.obj X` to the raised representable of `X`, naturally in `X : C`.
The common value universe is `max v₁ v₂ w`; the source and target hom universes are
independent. At `X`, its underlying forward map is
`sheafifyLift J ((hF.compUliftYonedaRestrictionIso).hom.app X) _`, where the presheaf map sends
`ULift.up g` to `ULift.up (hF.preimage g)`. Its underlying inverse is
`(F.uliftYonedaComparison).app X ≫ toSheafify J _`, where the first map sends `ULift.up f` to
`ULift.up (F.map f)`. Neither continuity nor cocontinuity is assumed.
