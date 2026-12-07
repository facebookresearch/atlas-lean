/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import MathlibExt.CategoryTheory.Tricategory.Gray.SourceModel.ComponentCubicalData
public import Mathlib.CategoryTheory.Bicategory.EqToHom
import all MathlibExt.CategoryTheory.Tricategory.Gray

/-! Both source cubical additivity clauses preserve the full original tensorator pastings. -/

@[expose] public section

namespace CategoryTheory.GrayCategory

open Category Bicategory GrayCategoryStruct

universe x w v u

attribute [local instance] GrayCategoryStruct.homBicategory
attribute [local instance] GrayCategoryStruct.homStrict

variable {T : Type u} [GrayCategory.{x, w, v} T]

/-- Additivity in the first source factor is the full original second-variable tensorator law. -/
theorem sourceCubicalData_comp_first {a b c : T}
    {q q' q'' : b ⟶ c} (theta : q ⟶ q') (theta' : q' ⟶ q'')
    {p p' : a ⟶ b} (eta : p ⟶ p') :
    let F := sourceCubicalData a b c
    (F.γ (theta ≫ theta') eta).hom =
      eqToHom (by simp) ≫ ((F.γ theta eta).hom ▷ (F.left p').map theta') ≫
        eqToHom (Category.assoc _ _ _) ≫ ((F.left p).map theta ◁ (F.γ theta' eta).hom) ≫
        eqToHom (by simp) := by
  dsimp only
  simpa only [sourceCubicalData, leftWhiskeringStrictFunctor,
    rightWhiskeringStrictFunctor, bicategoricalComp, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso,
    BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso,
    BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso,
    Bicategory.Strict.associator_eqToIso, Bicategory.Strict.leftUnitor_eqToIso,
    Bicategory.Strict.rightUnitor_eqToIso, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Bicategory.id_whiskerRight,
    Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id,
    eqToIso.hom, eqToIso.inv, Bicategory.whiskerLeft_eqToHom,
    Bicategory.eqToHom_whiskerRight, eqToHom_trans, eqToHom_trans_assoc, Category.assoc] using
    (GrayCategory.tensorator_comp_right eta theta theta')

/-- Additivity in the second source factor is the full original first-variable tensorator law. -/
theorem sourceCubicalData_comp_second {a b c : T}
    {q q' : b ⟶ c} (theta : q ⟶ q')
    {p p' p'' : a ⟶ b} (eta : p ⟶ p') (eta' : p' ⟶ p'') :
    let F := sourceCubicalData a b c
    (F.γ theta (eta ≫ eta')).hom =
      eqToHom (by simp) ≫ ((F.right q).map eta ◁ (F.γ theta eta').hom) ≫
        eqToHom (Category.assoc _ _ _).symm ≫ ((F.γ theta eta).hom ▷ (F.right q').map eta') ≫
        eqToHom (by simp) := by
  dsimp only
  simpa only [sourceCubicalData, leftWhiskeringStrictFunctor,
    rightWhiskeringStrictFunctor, bicategoricalComp, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso,
    BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso,
    BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso,
    Bicategory.Strict.associator_eqToIso, Bicategory.Strict.leftUnitor_eqToIso,
    Bicategory.Strict.rightUnitor_eqToIso, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Bicategory.id_whiskerRight,
    Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id,
    eqToIso.hom, eqToIso.inv, Bicategory.whiskerLeft_eqToHom,
    Bicategory.eqToHom_whiskerRight, eqToHom_trans, eqToHom_trans_assoc, Category.assoc] using
    (GrayCategory.tensorator_comp_left eta eta' theta)

end CategoryTheory.GrayCategory

#print axioms CategoryTheory.GrayCategory.sourceCubicalData_comp_first
#print axioms CategoryTheory.GrayCategory.sourceCubicalData_comp_second
