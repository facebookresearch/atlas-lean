/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.GridCylinderTorusTilingsRectTorusDistinctTilingsBurnside
import Mathlib.Tactic.NormNum

/-! # Tests for the torus Burnside count -/

namespace MathlibExtTest.Combinatorics.Enumerative.GridCylinderTorusTilingsRectTorusDistinctTilingsBurnside

private def R : Subgroup (DihedralGroup 4) where
  carrier := {g | g = .r 0 ∨ g = .r 2 ∨ g = .sr 0 ∨ g = .sr 2}
  one_mem' := Or.inl DihedralGroup.one_def
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rcases ha with rfl | rfl | rfl | rfl <;> decide

private instance : DecidablePred (· ∈ R) := fun g => by
  change Decidable (g = .r 0 ∨ g = .r 2 ∨ g = .sr 0 ∨ g = .sr 2)
  infer_instance

private instance : NeZero 2 := ⟨by decide⟩

private instance : NeZero 3 := ⟨by decide⟩

local instance : MulAction R Bool where
  smul _ b := b
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private theorem full_rect (g : DihedralGroup 4) (hg : g ∈ R) :
    g = .r 0 ∨ g = .r 2 ∨ g = .sr 0 ∨ g = .sr 2 := hg

example : (.r 0 : DihedralGroup 4) ∈ R := Or.inl rfl

example : (.r 2 : DihedralGroup 4) ∈ R := Or.inr (Or.inl rfl)

example : (.sr 0 : DihedralGroup 4) ∈ R := Or.inr (Or.inr (Or.inl rfl))

example : (.sr 2 : DihedralGroup 4) ∈ R := Or.inr (Or.inr (Or.inr rfl))

private theorem card_R : Nat.card R = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide

private def torusRel (F F' : ZMod 2 × ZMod 3 → Bool) : Prop :=
  ∃ v : ZMod 2 × ZMod 3, ∃ g : R,
    ∀ c, F' c = g⁻¹ • F (MetaMathlibExt.rectCellAction 2 3 g (c + v))

private theorem denom_2_3_4 : ((2 : ℕ) : ℚ) * ((3 : ℕ) : ℚ) * ((4 : ℕ) : ℚ) = 24 := by
  norm_num

example : (Nat.card (Quot torusRel) : ℚ) = 1 / 24 * ∑ g : R,
    (MetaMathlibExt.torusShiftSum 2 3 (MetaMathlibExt.rectCellAction 2 3 g)
      (MulAction.toPerm g : Equiv.Perm Bool) : ℚ) := by
  have h := MetaMathlibExt.rectTorus_distinctTilings_burnside (T := Bool) 2 3 R full_rect
  rw [card_R, denom_2_3_4] at h
  exact h

end MathlibExtTest.Combinatorics.Enumerative.GridCylinderTorusTilingsRectTorusDistinctTilingsBurnside
