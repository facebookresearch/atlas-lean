/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.CircleClassification
import Mathlib.Tactic

noncomputable section

open CircleCover Set Function

namespace CircleCoverTest

private abbrev U := UnitAddCircle
private abbrev labels (a b : ℕ) (h : b ∣ a) :=
  factorsEquiv (model_covering a) (model_covering b) (origin a)
    (by rw [model_card, model_card]; exact h)

private def half : (projection 2) ⁻¹' {(0 : U)} :=
  ⟨(ZMod.toAddCircle (1 : ZMod 2) : U), by
    change 2 • ZMod.toAddCircle (1 : ZMod 2) = 0
    rw [← map_nsmul, show 2 • (1 : ZMod 2) = 0 by decide, map_zero]⟩

private def shiftedTriple : {H : C(Model 6, Model 2) // projection 2 ∘ H = projection 6} :=
  ⟨(⟨fun t : U ↦ 3 • t + (half.val : U), by fun_prop⟩ : C(U, U)), funext fun t ↦ by
    change 2 • (3 • (t : U) + (half.val : U)) = 6 • (t : U)
    rw [nsmul_add, show 2 • (half.val : U) = 0 from half.property, add_zero, ← mul_smul]; rfl⟩

-- The second possible map from the six-sheeted to the two-sheeted cover is tripling followed
-- by a half-turn. Taking the inverse labeling recovers this map, not the unshifted tripling.
example : (labels 6 2 (by decide)).symm half = shiftedTriple := by
  apply (labels 6 2 (by decide)).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  rw [factorsEquiv_apply]
  change (half.val : U) = 3 • (0 : U) + (half.val : U)
  simp

example : Nat.card {H : C(Model 6, Model 2) // projection 2 ∘ H = projection 6} = 2 :=
  (Nat.card_congr (labels 6 2 (by decide))).trans (model_card 2)

example : ¬ ∃ H : C(Model 6, Model 4), projection 4 ∘ H = projection 6 := by
  rw [factor_iff (model_covering 6) (model_covering 4) 0, model_card, model_card]
  decide

example : (∃ H : C(Model 0, Model 4), projection 4 ∘ H = projection 0) ∧
    ¬ ∃ K : C(Model 4, Model 0), projection 0 ∘ K = projection 4 := by
  rw [factor_iff (model_covering 0) (model_covering 4) 0,
    factor_iff (model_covering 4) (model_covering 0) 0, model_card, model_card]
  decide

-- Nonstandard presentation: start the six-fold projection after a quarter-turn of the total
-- circle. Its chosen nonzero lift is sent to the zero mark of a standard model of index six.
private def shift := Homeomorph.addRight (ZMod.toAddCircle (1 : ZMod 4) : U)
private def alt (t : U) : U := projection 6 (shift t)
private lemma ac : IsCoveringMap alt := (model_covering 6).comp_homeomorph shift
example : alt 0 ≠ projection 6 0 := by
  change 6 • (0 + ZMod.toAddCircle (1 : ZMod 4)) ≠ 6 • (0 : U)
  rw [zero_add, nsmul_zero, ← map_nsmul, ne_eq, ZMod.toAddCircle_eq_zero]
  decide
private def mark : alt ⁻¹' {(0 : U)} :=
  ⟨shift.symm 0, by change projection 6 (shift (shift.symm 0)) = 0; rw [shift.apply_symm_apply];
                    exact (origin 6).property⟩
example : ∃ H : U ≃ₜ Model 6, H mark.val = (origin 6).val ∧ projection 6 ∘ H = alt := by
  refine ⟨shift, shift.apply_symm_apply _, rfl⟩

example : ∀ d, (∃ H : U ≃ₜ Model d, H mark.val = (origin d).val ∧ projection d ∘ H = alt) →
    d = 6 := by
  obtain ⟨d₀, _, hu⟩ := existsUnique_model ac mark
  have h6 := hu 6 ⟨shift, shift.apply_symm_apply _, rfl⟩
  exact fun d hd ↦ (hu d hd).trans h6.symm

example :
    let H := (FundamentalGroup.mapOfEq (projection 6) (origin 6).property).range
    let L : AddSubgroup ℤ :=
      Subgroup.toAddSubgroup (H.map (AddCircle.windingNumberIso 0).toMonoidHom)
    (12 : ℤ) ∈ L ∧ (5 : ℤ) ∉ L := by
  dsimp only
  have h := winding_range (model_covering 6) (origin 6)
  dsimp only at h
  rw [model_card] at h
  erw [h]
  simp only [Int.mem_zmultiples_iff]
  decide

end CircleCoverTest
