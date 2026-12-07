/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.CompositionNaturality
public import MathlibExt.CategoryTheory.Abelian.RightDerivedComparison

/-!
# Supplied coordinates for the native right-derived comparisons

The actual native mapped injective resolution retains its original
coaugmentation. The chosen-resolution homology model of exact
postcomposition agrees with the actual canonical Main comparison.
These coordinates preserve the existing more general Main APIs.
-/

@[expose] public noncomputable section

universe uC uD uE vC vD vE

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type uC} {D : Type uD} {E : Type uE}
  [Category.{vC} C] [Category.{vD} D] [Category.{vE} E]
  [Abelian C] [Abelian D] [Abelian E]

/-- The actual Main mapped resolution keeps the original degree-zero coaugmentation. -/
@[simp]
lemma mapInjectiveResolution_ι_f_zero (U : C ⥤ D) [U.Additive] [U.PreservesHomology]
    [U.PreservesInjectiveObjects] {X : C} (I : InjectiveResolution X) :
    (mapInjectiveResolution U I).ι.f 0 = U.map (I.ι.f 0) := by
  simp only [mapInjectiveResolution, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_map_f,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    CochainComplex.single₀ObjXSelf, Iso.refl_hom, Iso.refl_inv,
    Functor.map_id, Category.id_comp]

variable [HasInjectiveResolutions C]

private def postcompositionModel (F : C ⥤ D) [F.Additive]
    (U : D ⥤ E) [U.Additive] [U.PreservesHomology] (n : ℕ) (X : C) :
    U.obj ((F.rightDerived n).obj X) ≅ ((F ⋙ U).rightDerived n).obj X :=
  let I := injectiveResolution X
  U.mapIso (I.isoRightDerivedObj F n) ≪≫
    ((HomologicalComplex.mapHomologyFunctorIso (c := .up ℕ) n U).app
      ((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex)).symm ≪≫
        (I.isoRightDerivedObj (F ⋙ U) n).symm

private lemma postcompositionModel_eq_native (F : C ⥤ D) [F.Additive]
    (U : D ⥤ E) [U.Additive] [U.PreservesHomology] (n : ℕ) (X : C) :
    postcompositionModel F U n X = (F.rightDerivedCompIso U n).symm.app X := by
  apply Iso.ext
  simpa only [postcompositionModel, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc] using
      (rightDerivedCompIso_inv_app F U n X).symm

/-- The chosen-resolution exact-postcomposition coordinates, computed by native Main operators. -/
def rightDerivedCompIsoOfPreservesHomology (F : C ⥤ D) [F.Additive]
    (U : D ⥤ E) [U.Additive] [U.PreservesHomology] (n : ℕ) :
    F.rightDerived n ⋙ U ≅ (F ⋙ U).rightDerived n :=
  NatIso.ofComponents (postcompositionModel F U n) (by
    intro X Y f
    have hX := postcompositionModel_eq_native F U n X
    have hY := postcompositionModel_eq_native F U n Y
    simpa only [← hX, ← hY] using
      (F.rightDerivedCompIso U n).symm.hom.naturality f)

/-- The native canonical Main comparison has exactly these supplied-model coordinates. -/
lemma rightDerivedCompIso_eq_model (F : C ⥤ D) [F.Additive]
    (U : D ⥤ E) [U.Additive] [U.PreservesHomology] (n : ℕ) :
    F.rightDerivedCompIso U n = (rightDerivedCompIsoOfPreservesHomology F U n).symm := by
  ext X
  simpa only [rightDerivedCompIsoOfPreservesHomology, postcompositionModel,
    Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Category.assoc] using
      rightDerivedCompIso_hom_app F U n X

lemma rightDerivedCompIsoOfPreservesHomology_hom_app
    (F : C ⥤ D) [F.Additive] (U : D ⥤ E) [U.Additive] [U.PreservesHomology]
    (n : ℕ) (X : C) :
    (rightDerivedCompIsoOfPreservesHomology F U n).hom.app X =
      U.map ((injectiveResolution X).isoRightDerivedObj F n).hom ≫
        (HomologicalComplex.mapHomologyFunctorIso (c := .up ℕ) n U).inv.app
          ((F.mapHomologicalComplex (.up ℕ)).obj (injectiveResolution X).cocomplex) ≫
            ((injectiveResolution X).isoRightDerivedObj (F ⋙ U) n).inv := rfl

lemma rightDerivedCompIsoOfPreservesHomology_inv_app
    (F : C ⥤ D) [F.Additive] (U : D ⥤ E) [U.Additive] [U.PreservesHomology]
    (n : ℕ) (X : C) :
    (rightDerivedCompIsoOfPreservesHomology F U n).inv.app X =
      ((injectiveResolution X).isoRightDerivedObj (F ⋙ U) n).hom ≫
        (HomologicalComplex.mapHomologyFunctorIso (c := .up ℕ) n U).hom.app
          ((F.mapHomologicalComplex (.up ℕ)).obj (injectiveResolution X).cocomplex) ≫
            U.map ((injectiveResolution X).isoRightDerivedObj F n).inv := by
  simp only [rightDerivedCompIsoOfPreservesHomology, postcompositionModel,
    Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Category.assoc]

end CategoryTheory.Functor
