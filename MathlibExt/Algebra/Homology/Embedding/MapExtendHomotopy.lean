/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua

Portions are adapted from AxiomMath/Stacks,
StacksFrontier/Homology/DerivedIndexing/Extend.lean,
commit ea58435651f8d008abd1b5ec5e534e75a56957bb.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import MathlibExt.Algebra.Homology.Embedding.MapExtend
public import MathlibExt.Algebra.Homology.Embedding.ExtendHomologyFunctor

/-!
# Extension comparisons on homotopy categories

The existing termwise-functor and homology comparisons for extension by zero
descend along the quotient to homotopy categories. The constructions retain
arbitrary embeddings of complex shapes and independent category universes.
-/

@[expose] public section

noncomputable section

universe u₁ u₂ v₁ v₂ w₁ w₂

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {I : Type w₁} {I' : Type w₂} {c : ComplexShape I} {c' : ComplexShape I'}
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasZeroObject D]
  (F : C ⥤ D) [F.Additive] (e : c.Embedding c') [e.IsRelIff]

private def mapHomotopyCategoryExtendIsoAux :
    HomotopyCategory.quotient C c ⋙
        (F.mapHomotopyCategory c ⋙ e.extendHomotopyFunctor D) ≅
      HomotopyCategory.quotient C c ⋙
        (e.extendHomotopyFunctor C ⋙ F.mapHomotopyCategory c') :=
  Functor.isoWhiskerRight (F.mapHomologicalComplexExtendIso e) (HomotopyCategory.quotient D c')

/-- Applying an additive functor commutes with extension by zero on homotopy categories. -/
def mapHomotopyCategoryExtendIso :
    F.mapHomotopyCategory c ⋙ e.extendHomotopyFunctor D ≅
      e.extendHomotopyFunctor C ⋙ F.mapHomotopyCategory c' :=
  Quotient.natIsoLift _
    (Functor.isoWhiskerRight (F.mapHomologicalComplexExtendIso e)
      (HomotopyCategory.quotient D c'))

/-- On the class of a complex the comparison is the class of the existing cochain comparison. -/
theorem mapHomotopyCategoryExtendIso_hom_app (K : HomologicalComplex C c) :
    (F.mapHomotopyCategoryExtendIso e).hom.app
        ((HomotopyCategory.quotient C c).obj K) =
      (HomotopyCategory.quotient D c').map
        ((F.mapHomologicalComplexExtendIso e).hom.app K) := by
  let A : HomotopyCategory C c ⥤ HomotopyCategory D c' :=
    F.mapHomotopyCategory c ⋙ e.extendHomotopyFunctor D
  let B : HomotopyCategory C c ⥤ HomotopyCategory D c' :=
    e.extendHomotopyFunctor C ⋙ F.mapHomotopyCategory c'
  let τ : HomotopyCategory.quotient C c ⋙ A ⟶ HomotopyCategory.quotient C c ⋙ B :=
    (Functor.isoWhiskerRight (F.mapHomologicalComplexExtendIso e)
      (HomotopyCategory.quotient D c')).hom
  have h := Quotient.natTransLift_app (homotopic C c) A B τ K
  simpa only [mapHomotopyCategoryExtendIso, Quotient.natIsoLift, A, B, τ,
    HomotopyCategory.quotient, Functor.comp_obj,
    Functor.isoWhiskerRight_hom, whiskerRight_app] using h

end CategoryTheory.Functor

namespace HomotopyCategory

variable {I : Type w₁} {I' : Type w₂} {c : ComplexShape I} {c' : ComplexShape I'}
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C]
  [CategoryWithHomology C] (e : c.Embedding c') [e.IsRelIff]
  (j : I) (j' : I') (h : e.f j = j')

/-- Homology of extension by zero agrees with the original homology at a degree in the image,
as a natural isomorphism on homotopy categories. -/
def extendHomologyFunctorIso :
    e.extendHomotopyFunctor C ⋙ homologyFunctor C c' j' ≅ homologyFunctor C c j :=
  Quotient.natIsoLift _
    ((Functor.associator (quotient C c) (e.extendHomotopyFunctor C)
        (homologyFunctor C c' j')).symm ≪≫
      Functor.isoWhiskerRight (e.extendHomotopyFunctorFactors C) (homologyFunctor C c' j') ≪≫
      Functor.associator (e.extendFunctor C) (quotient C c') (homologyFunctor C c' j') ≪≫
      Functor.isoWhiskerLeft (e.extendFunctor C) (homologyFunctorFactors C c' j') ≪≫
      HomologicalComplex.extendHomologyFunctorIso e j j' h ≪≫
      (homologyFunctorFactors C c j).symm)

end HomotopyCategory
