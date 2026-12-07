/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityTransport.MorphismMates
import MathlibExt.CategoryTheory.Tricategory.Gray

/-! # The given Gray identity tensorator cells as their actual equality transports -/

noncomputable section

namespace CategoryTheory.Gurski.CubicalTritransformation

open Category Bicategory
open scoped GrayCategoryStruct

universe xT wT vT uT

variable {T : Type uT} [GrayCategory.{xT, wT, vT} T]

attribute [local instance] GrayCategoryStruct.homBicategory GrayCategoryStruct.homStrict

/-- The given identity-right tensorator keeps both actual source and target corrections. -/
theorem grayTensoratorIdRight_transport {a b c : T} {f f' : a ⟶ b}
    (η : f ⟶ f') (g : b ⟶ c) : IsEqualityTransport (GrayCategory.tensorator η (𝟙 g)) := by
  refine ⟨?_, ?_⟩
  · rw [GrayCategoryOps.whiskerL_id₂, GrayCategoryOps.whiskerL_id₂]
    simp only [Category.comp_id, Category.id_comp]
  · apply Iso.ext
    rw [GrayCategory.tensorator_id_right]
    simp only [bicategoricalComp, BicategoricalCoherence.iso,
      Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
      eqToIso.hom, eqToIso.inv,
      Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom,
      Category.assoc, eqToHom_trans]
    simp only [Category.id_comp, eqToHom_trans]

/-- The given identity-left tensorator retains its complete opposite parent corrections. -/
theorem grayTensoratorIdLeft_transport {a b c : T} (f : a ⟶ b) {g g' : b ⟶ c}
    (η : g ⟶ g') : IsEqualityTransport (GrayCategory.tensorator (𝟙 f) η) := by
  refine ⟨?_, ?_⟩
  · rw [GrayCategoryOps.whiskerR_id₂, GrayCategoryOps.whiskerR_id₂]
    simp only [Category.id_comp, Category.comp_id]
  · apply Iso.ext
    rw [GrayCategory.tensorator_id_left]
    simp only [bicategoricalComp, BicategoricalCoherence.iso,
      Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
      eqToIso.hom, eqToIso.inv,
      Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom,
      Category.assoc, eqToHom_trans]
    simp only [Category.id_comp, eqToHom_trans]

/-- Equality in the first two-cell slot uses the actual given identity tensorator law. -/
theorem grayTensoratorEqLeft_transport {a b c : T} {f f' : a ⟶ b}
    (p : f = f') {g g' : b ⟶ c} (η : g ⟶ g') :
    IsEqualityTransport (GrayCategory.tensorator (eqToHom p) η) := by
  cases p
  exact grayTensoratorIdLeft_transport f η

/-- Equality in the second slot retains the actual given identity-right law. -/
theorem grayTensoratorEqRight_transport {a b c : T} {f f' : a ⟶ b}
    (η : f ⟶ f') {g g' : b ⟶ c} (p : g = g') :
    IsEqualityTransport (GrayCategory.tensorator η (eqToHom p)) := by
  cases p
  exact grayTensoratorIdRight_transport η g

end CategoryTheory.Gurski.CubicalTritransformation
