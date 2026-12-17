/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.UpperAmplitudeGrothendieck
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedComposition

/-!
# Exact target change for unbounded right derivation

Let `C` be Grothendieck abelian, `F : C ⥤ D` additive, and `G : D ⥤ E`
exact and additive. The right derived functor of `F ⋙ G` identifies with the
right derived functor of `F` followed by `G.mapDerivedCategory`. The forward
map is the comparison for composition of derived functors. Its unit equation
retains the cochain-localization factors of `G`.

K-injective replacement in `C` proves that this comparison is an isomorphism
for every unbounded input. The categories and their derived worlds are
independent, and no adjunction for `G` is required.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC gC wC uD vD wD uE vE wE

namespace CategoryTheory.Functor

private theorem isIso_cochainUnit_at_KInjective
    {C : Type uC} [Category.{vC} C] [Abelian C]
    [IsGrothendieckAbelian.{gC} C] [HasDerivedCategory.{wC} C]
    {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
    (F : C ⥤ D) [F.Additive] (I : CochainComplex C ℤ) [I.IsKInjective] :
    IsIso (F.rightDerivedFunctorCochainUnit.app I) := by
  let u := F.rightDerivedFunctorCochainUnit.app I
  let c := F.rightDerivedFunctorCochainHomotopyIso.app (DerivedCategory.Q.obj I)
  letI : IsIso (u ≫ c.hom) :=
    F.isIso_rightDerivedFunctorCochainUnit_comp_homotopyIso_of_isKInjective I
  let e := asIso (u ≫ c.hom) ≪≫ c.symm
  have he : e.hom = u := by
    change (u ≫ c.hom) ≫ c.inv = u
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← he]
  infer_instance

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [IsGrothendieckAbelian.{gC} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasDerivedCategory.{wE} E]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- The canonical derived-composition map compares derivation of `F ⋙ G` with
derivation of `F` followed by the derived-category functor induced by exact `G`. -/
def rightDerivedCochainPostcomposition :
    (F ⋙ G).rightDerivedFunctorCochain ⟶
      F.rightDerivedFunctorCochain ⋙ G.mapDerivedCategory :=
  natTransOfIsRightDerivedFunctorComp
    (mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ))
    DerivedCategory.Q DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso C (.up ℤ)) F.rightDerivedFunctorCochainUnit
    G.mapDerivedCategoryFactors.inv (F ⋙ G).rightDerivedFunctorCochainUnit

/-- The postcomposition map preserves the original composite unit through the
cochain composition isomorphism and the localization factor of `G`. -/
theorem rightDerivedCochainPostcomposition_unit :
    (F ⋙ G).rightDerivedFunctorCochainUnit ≫
        whiskerLeft DerivedCategory.Q (rightDerivedCochainPostcomposition F G) =
      whiskerRight (mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).inv
          DerivedCategory.Q ≫
        (associator (F.mapHomologicalComplex (.up ℤ))
          (G.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q).hom ≫
        whiskerLeft (F.mapHomologicalComplex (.up ℤ)) G.mapDerivedCategoryFactors.inv ≫
        (associator (F.mapHomologicalComplex (.up ℤ))
          DerivedCategory.Q G.mapDerivedCategory).inv ≫
        whiskerRight F.rightDerivedFunctorCochainUnit G.mapDerivedCategory ≫
        (associator DerivedCategory.Q F.rightDerivedFunctorCochain G.mapDerivedCategory).hom :=
  comp_whiskerLeft_natTransOfIsRightDerivedFunctorComp
    (mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ))
    DerivedCategory.Q DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso C (.up ℤ)) F.rightDerivedFunctorCochainUnit
    G.mapDerivedCategoryFactors.inv (F ⋙ G).rightDerivedFunctorCochainUnit

/-- At a cochain complex, the postcomposition unit equation retains the mapped
unit of `F` and the inverse localization factor of `G`. -/
theorem rightDerivedCochainPostcomposition_unit_app (K : CochainComplex C ℤ) :
    (F ⋙ G).rightDerivedFunctorCochainUnit.app K ≫
        (rightDerivedCochainPostcomposition F G).app (DerivedCategory.Q.obj K) =
      DerivedCategory.Q.map
          ((mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).inv.app K) ≫
        G.mapDerivedCategoryFactors.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
        G.mapDerivedCategory.map (F.rightDerivedFunctorCochainUnit.app K) :=
  comp_natTransOfIsRightDerivedFunctorComp_app
    (mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ))
    DerivedCategory.Q DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso C (.up ℤ)) F.rightDerivedFunctorCochainUnit
    G.mapDerivedCategoryFactors.inv (F ⋙ G).rightDerivedFunctorCochainUnit K

private theorem isIso_postcomposition_at_KInjective
    (I : CochainComplex C ℤ) [I.IsKInjective] :
    IsIso ((rightDerivedCochainPostcomposition F G).app (DerivedCategory.Q.obj I)) := by
  letI := isIso_cochainUnit_at_KInjective (F ⋙ G) I
  letI := isIso_cochainUnit_at_KInjective F I
  exact isIso_natTransOfIsRightDerivedFunctorComp_app
    (mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ))
    DerivedCategory.Q DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso C (.up ℤ)) F.rightDerivedFunctorCochainUnit
    G.mapDerivedCategoryFactors.inv (F ⋙ G).rightDerivedFunctorCochainUnit I

private theorem isIso_postcomposition_Q_obj (K : CochainComplex C ℤ) :
    IsIso ((rightDerivedCochainPostcomposition F G).app (DerivedCategory.Q.obj K)) := by
  let I := (CochainComplex.kInjectiveResolutionFunctor C).obj K
  let q := (CochainComplex.kInjectiveResolutionInclusion C).app K
  letI : I.IsKInjective := by dsimp only [I]; infer_instance
  letI : QuasiIso q := by dsimp only [q]; infer_instance
  let ξ := rightDerivedCochainPostcomposition F G
  let S := (F ⋙ G).rightDerivedFunctorCochain
  let T := F.rightDerivedFunctorCochain ⋙ G.mapDerivedCategory
  let eq := asIso (DerivedCategory.Q.map q)
  letI : IsIso (ξ.app (DerivedCategory.Q.obj I)) :=
    isIso_postcomposition_at_KInjective F G I
  let e := S.mapIso eq ≪≫ asIso (ξ.app (DerivedCategory.Q.obj I)) ≪≫ (T.mapIso eq).symm
  have he : e.hom = ξ.app (DerivedCategory.Q.obj K) := by
    apply (cancel_mono (T.mapIso eq).hom).1
    simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    exact ξ.naturality eq.hom
  rw [← he]
  infer_instance

private theorem isIso_postcomposition_app (X : DerivedCategory C) :
    IsIso ((rightDerivedCochainPostcomposition F G).app X) := by
  let Q : CochainComplex C ℤ ⥤ DerivedCategory C := DerivedCategory.Q
  let K := Q.objPreimage X
  let eq := Q.objObjPreimageIso X
  let ξ := rightDerivedCochainPostcomposition F G
  let S := (F ⋙ G).rightDerivedFunctorCochain
  let T := F.rightDerivedFunctorCochain ⋙ G.mapDerivedCategory
  letI : IsIso (ξ.app (Q.obj K)) := isIso_postcomposition_Q_obj F G K
  let e := (S.mapIso eq).symm ≪≫ asIso (ξ.app (Q.obj K)) ≪≫ T.mapIso eq
  have he : e.hom = ξ.app X := by
    apply (cancel_epi (S.mapIso eq).hom).1
    simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.hom_inv_id_assoc, Category.id_comp]
    exact (ξ.naturality eq.hom).symm
  rw [← he]
  infer_instance

/-- Exact additive target change commutes with unbounded right derivation from
a Grothendieck abelian source, through the canonical composition comparison. -/
def rightDerivedCochainPostcompositionIso :
    (F ⋙ G).rightDerivedFunctorCochain ≅
      F.rightDerivedFunctorCochain ⋙ G.mapDerivedCategory :=
  NatIso.ofComponents
    (fun X => by
      letI : IsIso ((rightDerivedCochainPostcomposition F G).app X) := by
        exact isIso_postcomposition_app F G X
      exact asIso ((rightDerivedCochainPostcomposition F G).app X))
    (by intro X Y f; exact (rightDerivedCochainPostcomposition F G).naturality f)

/-- The forward map of the exact-target isomorphism is the canonical
derived-composition comparison. -/
theorem rightDerivedCochainPostcompositionIso_hom :
    (rightDerivedCochainPostcompositionIso F G).hom =
      rightDerivedCochainPostcomposition F G := by
  ext X
  rfl

/-- The exact-target isomorphism identifies the composite cochain unit with
the unit of `F` mapped through the original localization factors of `G`. -/
theorem rightDerivedCochainPostcompositionIso_unit_app (K : CochainComplex C ℤ) :
    (F ⋙ G).rightDerivedFunctorCochainUnit.app K ≫
        (rightDerivedCochainPostcompositionIso F G).hom.app (DerivedCategory.Q.obj K) =
      DerivedCategory.Q.map
          ((mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).inv.app K) ≫
        G.mapDerivedCategoryFactors.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
        G.mapDerivedCategory.map (F.rightDerivedFunctorCochainUnit.app K) := by
  rw [rightDerivedCochainPostcompositionIso_hom]
  exact rightDerivedCochainPostcomposition_unit_app F G K

/-- The inverse exact-target comparison recovers the original composite unit
from the mapped unit of `F` in the same localization coordinates. -/
theorem rightDerivedCochainPostcompositionIso_unit_inv_app (K : CochainComplex C ℤ) :
    (DerivedCategory.Q.map
        ((mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).inv.app K) ≫
      G.mapDerivedCategoryFactors.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
      G.mapDerivedCategory.map (F.rightDerivedFunctorCochainUnit.app K)) ≫
        (rightDerivedCochainPostcompositionIso F G).inv.app (DerivedCategory.Q.obj K) =
      (F ⋙ G).rightDerivedFunctorCochainUnit.app K := by
  rw [← rightDerivedCochainPostcompositionIso_unit_app F G K]
  simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

end CategoryTheory.Functor
