/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`StacksFrontier/Homology/DerivedIndexing/Extend.lean`
(AxiomMath/Stacks, https://github.com/AxiomMath/Stacks,
revision ea58435651f8d008abd1b5ec5e534e75a56957bb):
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The source files carry no individual author or copyright notice.
Modification notice: descend the extension and homology comparisons through
the homotopy quotient, retaining arbitrary shape embeddings and independent
universes.
-/

module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import MathlibExt.Algebra.Homology.Embedding.MapExtend
public import MathlibExt.Algebra.Homology.Embedding.ExtendHomologyFunctor

/-!
# Extension comparisons on homotopy categories

Extension by zero along an embedding of complex shapes commutes with an
additive coefficient functor. Its homology at every degree in the image
agrees naturally with the original complex's homology. The coefficient,
index and morphism universes remain independent.

## References

* C. Weibel, *An Introduction to Homological Algebra* (1994), Chapter 10,
  "The Derived Category".
* The Stacks Project, "Derived Categories", revision
  `a04446e57ec1fbc252a871afcec7752fb2807b14`.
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
  let σ : HomotopyCategory.quotient C c ⋙ A ⟶ HomotopyCategory.quotient C c ⋙ B :=
    whiskerRight (F.mapHomologicalComplexExtendIso e).hom (HomotopyCategory.quotient D c')
  have hτσ : τ = σ :=
    Functor.isoWhiskerRight_hom (F.mapHomologicalComplexExtendIso e)
      (HomotopyCategory.quotient D c')
  have hLift :
      (Quotient.natTransLift (homotopic C c) τ).app
          ((HomotopyCategory.quotient C c).obj K) =
        (Quotient.natTransLift (homotopic C c) σ).app
          ((HomotopyCategory.quotient C c).obj K) :=
    congrArg (fun t : HomotopyCategory.quotient C c ⋙ A ⟶
        HomotopyCategory.quotient C c ⋙ B =>
      (Quotient.natTransLift (homotopic C c) t).app
        ((HomotopyCategory.quotient C c).obj K)) hτσ
  have hGetter := Quotient.natTransLift_app (homotopic C c) A B σ K
  have hComponent : σ.app K =
      (HomotopyCategory.quotient D c').map
        ((F.mapHomologicalComplexExtendIso e).hom.app K) :=
    whiskerRight_app (F.mapHomologicalComplexExtendIso e).hom
      (HomotopyCategory.quotient D c') K
  dsimp only [Functor.comp_obj] at hLift hGetter hComponent ⊢
  have hStart : (F.mapHomotopyCategoryExtendIso e).hom.app
        ((HomotopyCategory.quotient C c).obj K) =
      (Quotient.natTransLift (homotopic C c) τ).app
        ((HomotopyCategory.quotient C c).obj K) := rfl
  exact hStart.trans (hLift.trans (hGetter.trans hComponent))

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
