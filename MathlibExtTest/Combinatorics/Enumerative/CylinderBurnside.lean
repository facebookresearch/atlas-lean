/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CylinderBurnside

/-! # Tests for the cylinder Burnside count -/

namespace MetaMathlibExt

private abbrev R : Subgroup (DihedralGroup 4) := ⊥
private abbrev Cell := ZMod 1 × ZMod 1
private abbrev Tiling := Cell → Bool

local instance : MulAction R Bool where
  smul _ b := b
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private theorem bot_rect (g : DihedralGroup 4) (hg : g ∈ R) :
    g = .r 0 ∨ g = .r 2 ∨ g = .sr 0 ∨ g = .sr 2 :=
  Or.inl ((Subgroup.mem_bot.mp hg).trans DihedralGroup.one_def)

private def cylinderRel (F F' : Tiling) : Prop :=
  ∃ a : ZMod 1, ∃ g : R,
    ∀ c, F' c = g⁻¹ • F (rectCellAction 1 1 g (c.1 + a, c.2))

-- Evaluation at the unique cell classifies every orbit, including distinguishing both colors.
example : Nat.card (Quot cylinderRel) = 2 := by
  let e : Quot cylinderRel ≃ Bool :=
    { toFun := Quot.lift (fun F => F (0, 0)) (by
        rintro F F' ⟨a, g, h⟩
        have hx : rectCellAction 1 1 g ((0 : ZMod 1) + a, 0) = (0, 0) :=
          Subsingleton.elim _ _
        have h' := (h (0, 0)).symm
        change F (rectCellAction 1 1 g ((0 : ZMod 1) + a, 0)) = F' (0, 0) at h'
        simpa only [hx] using h')
      invFun := fun b => Quot.mk cylinderRel (fun _ => b)
      left_inv := by
        intro q
        induction q using Quot.ind with
        | _ F =>
          apply Quot.sound
          exact ⟨0, 1, fun c => congrArg F (Subsingleton.elim _ _)⟩
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

-- Independently compute the fixed-tiling sum for the one shift and one group element.
example : (1 : ℚ) / (1 * Nat.card R) * ∑ g : R,
    (cylinderShiftSum 1 1 (rectCellAction 1 1 g) (MulAction.toPerm g : Equiv.Perm Bool) : ℚ) = 2 := by
  classical
  rw [Fintype.sum_unique]
  change (1 : ℚ) / (1 * Nat.card R) *
    (cylinderShiftSum 1 1 (rectCellAction 1 1 (1 : R)) (MulAction.toPerm (1 : R)) : ℚ) = 2
  rw [Nat.card_eq_fintype_card, Fintype.card_unique]
  have hperm : (MulAction.toPerm (1 : R) : Equiv.Perm Bool) = 1 := by
    apply Equiv.ext
    intro b
    exact one_smul R b
  have h := cylinder_identity 1 1 (1 : Equiv.Perm Bool) (one_pow 1)
  rw [show ((1 : R) : DihedralGroup 4) = .r 0 from DihedralGroup.one_def,
    rectCellAction_r_zero, hperm, h]
  simp

example : (Nat.card (Quot cylinderRel) : ℚ) = 1 / (1 * Nat.card R) * ∑ g : R,
    (cylinderShiftSum 1 1 (rectCellAction 1 1 g) (MulAction.toPerm g : Equiv.Perm Bool) : ℚ) := by
  classical
  have h := cylinder_distinctTilings_burnside (T := Bool) 1 1 R bot_rect
  simp only [Fintype.sum_unique, Nat.cast_one] at h ⊢
  exact h

end MetaMathlibExt
