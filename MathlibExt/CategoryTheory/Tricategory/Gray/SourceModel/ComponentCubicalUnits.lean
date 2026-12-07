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

/-! Both complete source cubical identity clauses retain the original tensorator unit values. -/

@[expose] public section

namespace CategoryTheory.GrayCategory

open Category Bicategory GrayCategoryStruct

universe x w v u

attribute [local instance] GrayCategoryStruct.homBicategory
attribute [local instance] GrayCategoryStruct.homStrict

variable {T : Type u} [GrayCategory.{x, w, v} T]

/-- The source first-variable identity uses the actual original right tensorator unit law. -/
theorem sourceCubicalData_id_first {a b c : T}
    (q : b ⟶ c) {p p' : a ⟶ b} (eta : p ⟶ p') :
    ((sourceCubicalData a b c).γ (𝟙 q) eta).hom = eqToHom (by simp) := by
  change (tensorator eta (𝟙 q)).hom = _
  rw [GrayCategory.tensorator_id_right]
  dsimp (config := { instances := true }) only [bicategoricalComp,
    BicategoricalCoherence.right, BicategoricalCoherence.left', BicategoricalCoherence.refl]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv, Bicategory.whiskerLeft_eqToHom,
    Bicategory.eqToHom_whiskerRight, eqToHom_trans, Category.id_comp]
  rfl

/-- The source second-variable identity uses the actual original left tensorator unit law. -/
theorem sourceCubicalData_id_second {a b c : T}
    {q q' : b ⟶ c} (theta : q ⟶ q') (p : a ⟶ b) :
    ((sourceCubicalData a b c).γ theta (𝟙 p)).hom = eqToHom (by simp) := by
  change (tensorator (𝟙 p) theta).hom = _
  rw [GrayCategory.tensorator_id_left]
  dsimp (config := { instances := true }) only [bicategoricalComp,
    BicategoricalCoherence.left, BicategoricalCoherence.right', BicategoricalCoherence.refl]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv, Bicategory.whiskerLeft_eqToHom,
    Bicategory.eqToHom_whiskerRight, eqToHom_trans, Category.id_comp]
  rfl

end CategoryTheory.GrayCategory

#print axioms CategoryTheory.GrayCategory.sourceCubicalData_id_first
#print axioms CategoryTheory.GrayCategory.sourceCubicalData_id_second
