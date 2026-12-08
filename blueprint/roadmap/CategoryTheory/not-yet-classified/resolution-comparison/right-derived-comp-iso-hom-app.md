# Right Derived Comp Iso hom app

Let `C`, `D` and `E` be abelian categories, with injective resolutions in `C`.
For additive `F : C ⥤ D` and additive homology-preserving `U : D ⥤ E`, in every degree
`n : ℕ` and at every `Y : C`, set `R := injectiveResolution Y`,
`K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex`, and
`B := (HomologicalComplex.mapHomologyFunctorIso (c := ComplexShape.up ℕ) n U).app K`.
The forward native comparison, from `((F ⋙ U).rightDerived n).obj Y` to
`U.obj ((F.rightDerived n).obj Y)`, satisfies
```
(F.rightDerivedCompIso U n).hom.app Y =
  (R.isoRightDerivedObj (F ⋙ U) n).hom ≫ B.hom ≫ U.map (R.isoRightDerivedObj F n).inv
```
The ordered maps first compare the composite derived functor with homology on the
chosen resolution, then use the homology-preservation isomorphism for `U`, and finally
apply `U` to the inverse of the chosen-resolution comparison for `F`.
