# Comp Ulift Yoneda Sheafified Restriction Iso inv app hom

For subcanonical `J` and `K`, `HasWeakSheafify J (Type (max v₁ v₂ w))` and fully faithful
`F`, the underlying inverse component at `X : C` of the sheafified represented-object
comparison is `(F.uliftYonedaComparison).app X ≫ toSheafify J (F.op ⋙ uliftYoneda.obj (F.obj X))`,
where the raised presheaves take values in `Type (max v₁ v₂ w)`.
