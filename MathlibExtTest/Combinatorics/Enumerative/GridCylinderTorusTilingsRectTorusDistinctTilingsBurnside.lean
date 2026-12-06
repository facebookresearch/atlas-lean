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
  smul g b := match g.val with
    | .r _ => b
    | .sr _ => !b
  one_smul _ := rfl
  mul_smul a b c := by
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    cases a <;> cases b <;> cases c <;> rfl

private theorem full_rect (g : DihedralGroup 4) (hg : g ∈ R) :
    g = .r 0 ∨ g = .r 2 ∨ g = .sr 0 ∨ g = .sr 2 := hg

private def r0 : R := ⟨.r 0, Or.inl rfl⟩

private def r2 : R := ⟨.r 2, Or.inr (Or.inl rfl)⟩

private def sr0 : R := ⟨.sr 0, Or.inr (Or.inr (Or.inl rfl))⟩

private def sr2 : R := ⟨.sr 2, Or.inr (Or.inr (Or.inr rfl))⟩

example : r0 • false = false ∧ r0 • true = true := by decide

example : r2 • false = false ∧ r2 • true = true := by decide

example : sr0⁻¹ • false = true ∧ sr0⁻¹ • true = false := by decide

example : sr2⁻¹ • false = true ∧ sr2⁻¹ • true = false := by decide

private theorem card_R : Nat.card R = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide

private def torusRel (S : Subgroup (DihedralGroup 4)) [MulAction S Bool]
    (F F' : ZMod 2 × ZMod 3 → Bool) : Prop :=
  ∃ v : ZMod 2 × ZMod 3, ∃ g : S,
    ∀ c, F' c = g⁻¹ • F (MetaMathlibExt.rectCellAction 2 3 g (c + v))

private theorem shift_r0 :
    MetaMathlibExt.torusShiftSum 2 3 (MetaMathlibExt.rectCellAction 2 3 r0)
      (MulAction.toPerm r0 : Equiv.Perm Bool) = 84 := by
  decide +kernel

private theorem shift_r2 :
    MetaMathlibExt.torusShiftSum 2 3 (MetaMathlibExt.rectCellAction 2 3 r2)
      (MulAction.toPerm r2 : Equiv.Perm Bool) = 72 := by
  decide +kernel

private theorem shift_sr0 :
    MetaMathlibExt.torusShiftSum 2 3 (MetaMathlibExt.rectCellAction 2 3 sr0)
      (MulAction.toPerm sr0 : Equiv.Perm Bool) = 12 := by
  decide +kernel

private theorem shift_sr2 :
    MetaMathlibExt.torusShiftSum 2 3 (MetaMathlibExt.rectCellAction 2 3 sr2)
      (MulAction.toPerm sr2 : Equiv.Perm Bool) = 24 := by
  decide +kernel

private theorem shiftSum_R :
    (∑ g : R, MetaMathlibExt.torusShiftSum 2 3 (MetaMathlibExt.rectCellAction 2 3 g)
      (MulAction.toPerm g : Equiv.Perm Bool)) = 192 := by
  have huniv : (Finset.univ : Finset R) = {r0, r2, sr0, sr2} := by decide +kernel
  rw [huniv]
  simp only [Finset.sum_insert (by decide : r0 ∉ ({r2, sr0, sr2} : Finset R)),
    Finset.sum_insert (by decide : r2 ∉ ({sr0, sr2} : Finset R)),
    Finset.sum_insert (by decide : sr0 ∉ ({sr2} : Finset R)), Finset.sum_singleton]
  rw [shift_r0, shift_r2, shift_sr0, shift_sr2]
  decide

private theorem full_count : (Nat.card (Quot (torusRel R)) : ℚ) = 8 := by
  have h := MetaMathlibExt.rectTorus_distinctTilings_burnside (T := Bool) 2 3 R full_rect
  rw [← Nat.cast_sum, shiftSum_R, card_R] at h
  exact h.trans (by norm_num)

private instance : DecidablePred (· ∈ (⊥ : Subgroup (DihedralGroup 4))) := fun g => by
  change Decidable (g = 1)
  infer_instance

local instance : MulAction (⊥ : Subgroup (DihedralGroup 4)) Bool where
  smul _ b := b
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private theorem bottom_rect (g : DihedralGroup 4)
    (hg : g ∈ (⊥ : Subgroup (DihedralGroup 4))) :
    g = .r 0 ∨ g = .r 2 ∨ g = .sr 0 ∨ g = .sr 2 :=
  Or.inl ((Subgroup.mem_bot.mp hg).trans DihedralGroup.one_def)

example : (.r 2 : DihedralGroup 4) ∉ (⊥ : Subgroup (DihedralGroup 4)) := by decide

private theorem identity_shiftSum :
    MetaMathlibExt.torusShiftSum 2 3 id (1 : Equiv.Perm Bool) = 84 := by
  rw [MetaMathlibExt.rectangularTorus_identity 2 3 1 (one_pow 1)]
  decide +kernel

private theorem bottom_count :
    (Nat.card (Quot (torusRel (⊥ : Subgroup (DihedralGroup 4)))) : ℚ) = 14 := by
  have h := MetaMathlibExt.rectTorus_distinctTilings_burnside (T := Bool) 2 3
    (⊥ : Subgroup (DihedralGroup 4)) bottom_rect
  have hcard : Nat.card (⊥ : Subgroup (DihedralGroup 4)) = 1 := by
    rw [Nat.card_eq_fintype_card]
    decide
  simp only [Fintype.sum_unique, Unique.default_eq (1 : (⊥ : Subgroup (DihedralGroup 4))),
    MulAction.toPerm_one, Subgroup.coe_one,
    DihedralGroup.one_def, MetaMathlibExt.rectCellAction_r_zero, identity_shiftSum, hcard] at h
  exact h.trans (by norm_num)

end MathlibExtTest.Combinatorics.Enumerative.GridCylinderTorusTilingsRectTorusDistinctTilingsBurnside
