/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedKInjectiveModel
public import MathlibExt.Algebra.Homology.KInjective.HomotopyModelMaps

/-!
# Native right-derived computation from homotopy models

The original cochain-derived unit factors through the native
homotopy-derived unit and canonical quotient comparison Isos.
Its K-injective computation therefore gives the same computation
in the bounded homotopy category. Original maps induce canonical
model maps through native localization and its target-K-injective
hom equivalence. Thus no strict chain-map lift is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD wC wD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
    [HasDerivedCategory.{wC} C]
    {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
    (F : C ⥤ D) [F.Additive]

/-- The native homotopy-derived unit is an Iso on the same K-injective model. -/
theorem rightDerivedFunctorPlusUnith_isIso_of_isKInjective
    (I : HomotopyCategory.Plus C) [I.obj.as.IsKInjective] :
    IsIso (F.rightDerivedFunctorPlusUnith.app I) := by
  have hp : CochainComplex.plus C I.obj.as :=
    (HomotopyCategory.plus_quotient_obj_iff I.obj.as).mp I.property
  let K : CochainComplex.Plus C := ⟨I.obj.as, hp⟩
  have hI : (HomotopyCategory.Plus.quotient C).obj K = I := rfl
  let p := (DerivedCategory.Plus.quotientCompQhIso D).inv.app
      (F.mapCochainComplexPlus.obj K) ≫
    DerivedCategory.Plus.Qh.map (F.quotientCompMapHomotopyCategoryPlusIso.inv.app K)
  let s := F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.quotientCompQhIso C).hom.app K)
  haveI : K.obj.IsKInjective := by assumption
  letI : IsIso (F.rightDerivedFunctorPlusUnit.app K) :=
    rightDerivedFunctorPlusUnit_isIso_of_isKInjective F K
  have h : F.rightDerivedFunctorPlusUnit.app K =
      p ≫ F.rightDerivedFunctorPlusUnith.app I ≫ s := by
    simp only [F.rightDerivedFunctorPlusUnit_app, p, s, Category.assoc, hI]
  letI : IsIso (p ≫ F.rightDerivedFunctorPlusUnith.app I ≫ s) := by rw [← h]; infer_instance
  letI : IsIso p := by dsimp only [p]; infer_instance
  letI : IsIso s := by dsimp only [s]; infer_instance
  letI : IsIso (F.rightDerivedFunctorPlusUnith.app I ≫ s) :=
    IsIso.of_isIso_comp_left p _
  exact IsIso.of_isIso_comp_right (F.rightDerivedFunctorPlusUnith.app I) s

/-- An actual homotopy-category model computes the original native derived value. -/
def rightDerivedFunctorPlusHomotopyModelIso
    (A I : HomotopyCategory.Plus C) [I.obj.as.IsKInjective]
    (α : A ⟶ I) (hα : HomotopyCategory.Plus.quasiIso C α) :
    F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Qh.obj A) ≅
      DerivedCategory.Plus.Qh.obj (F.mapHomotopyCategoryPlus.obj I) := by
  letI : IsIso (DerivedCategory.Plus.Qh.map α) :=
    Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C) α hα
  letI : IsIso (F.rightDerivedFunctorPlusUnith.app I) :=
    rightDerivedFunctorPlusUnith_isIso_of_isKInjective F I
  exact F.rightDerivedFunctorPlus.mapIso (asIso (DerivedCategory.Plus.Qh.map α)) ≪≫
    (asIso (F.rightDerivedFunctorPlusUnith.app I)).symm

/-- The model comparison retains the original derived localization map. -/
@[reassoc]
theorem rightDerivedFunctorPlusHomotopyModelIso_hom_unit
    (A I : HomotopyCategory.Plus C) [I.obj.as.IsKInjective]
    (α : A ⟶ I) (hα : HomotopyCategory.Plus.quasiIso C α) :
    (rightDerivedFunctorPlusHomotopyModelIso F A I α hα).hom ≫
        F.rightDerivedFunctorPlusUnith.app I =
      F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Qh.map α) := by
  letI : IsIso (F.rightDerivedFunctorPlusUnith.app I) :=
    rightDerivedFunctorPlusUnith_isIso_of_isKInjective F I
  change (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Qh.map α) ≫
      (asIso (F.rightDerivedFunctorPlusUnith.app I)).inv) ≫
      (asIso (F.rightDerivedFunctorPlusUnith.app I)).hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Original compatible homotopy maps induce the same native derived/model square. -/
@[reassoc]
theorem rightDerivedFunctorPlusHomotopyModelIso_naturality
    (A B I J : HomotopyCategory.Plus C) [I.obj.as.IsKInjective] [J.obj.as.IsKInjective]
    (α : A ⟶ I) (hα : HomotopyCategory.Plus.quasiIso C α)
    (β : B ⟶ J) (hβ : HomotopyCategory.Plus.quasiIso C β)
    (f : A ⟶ B) (g : I ⟶ J) (h : α ≫ g = f ≫ β) :
    F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Qh.map f) ≫
        (rightDerivedFunctorPlusHomotopyModelIso F B J β hβ).hom =
      (rightDerivedFunctorPlusHomotopyModelIso F A I α hα).hom ≫
        DerivedCategory.Plus.Qh.map (F.mapHomotopyCategoryPlus.map g) := by
  letI : IsIso (F.rightDerivedFunctorPlusUnith.app J) :=
    rightDerivedFunctorPlusUnith_isIso_of_isKInjective F J
  apply (cancel_mono (F.rightDerivedFunctorPlusUnith.app J)).mp
  have hn := F.rightDerivedFunctorPlusUnith.naturality g
  change DerivedCategory.Plus.Qh.map (F.mapHomotopyCategoryPlus.map g) ≫
      F.rightDerivedFunctorPlusUnith.app J =
    F.rightDerivedFunctorPlusUnith.app I ≫
      F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Qh.map g) at hn
  simp only [Category.assoc, rightDerivedFunctorPlusHomotopyModelIso_hom_unit,
    rightDerivedFunctorPlusHomotopyModelIso_hom_unit_assoc, hn,
    ← Functor.map_comp, ← h]

/-- The native canonical map computes an original morphism without a supplied model lift. -/
@[reassoc]
theorem rightDerivedFunctorPlusHomotopyModelIso_canonical_map
    (A B I J : HomotopyCategory.Plus C) [I.obj.as.IsKInjective] [J.obj.as.IsKInjective]
    (α : A ⟶ I) (hα : HomotopyCategory.Plus.quasiIso C α)
    (β : B ⟶ J) (hβ : HomotopyCategory.Plus.quasiIso C β) (f : A ⟶ B) :
    F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Qh.map f) ≫
        (rightDerivedFunctorPlusHomotopyModelIso F B J β hβ).hom =
      (rightDerivedFunctorPlusHomotopyModelIso F A I α hα).hom ≫
        DerivedCategory.Plus.Qh.map (F.mapHomotopyCategoryPlus.map
          (HomotopyCategory.Plus.canonicalModelMap A B I J α hα β f)) :=
  rightDerivedFunctorPlusHomotopyModelIso_naturality F A B I J α hα β hβ f _
    (HomotopyCategory.Plus.canonicalModelMap_square A B I J α hα β f)

end CategoryTheory.Functor
