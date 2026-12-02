/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SquareGridQuarterTurnEven
import Mathlib.Tactic.FinCases

open MetaMathlibExt

private theorem r00 : cellR 2 (0, 0) = (1, 0) := by rw [cellR_apply]; decide
private theorem r10 : cellR 2 (1, 0) = (1, 1) := by rw [cellR_apply]; decide
private theorem r11 : cellR 2 (1, 1) = (0, 1) := by rw [cellR_apply]; decide
private theorem r01 : cellR 2 (0, 1) = (0, 0) := by rw [cellR_apply]; decide

-- The four listed cells exhaust the board; the edge equations force a fixed
-- two-color assignment to be constant. Both constant assignments work.
example : fixedTilingCount (cellR 2) (1 : Equiv.Perm Bool) = 2 := by
  rw [fixedTilingCount_eq_card_filter, ← Fintype.card_subtype]
  change Fintype.card {F : ZMod 2 × ZMod 2 → Bool // ∀ c, F (cellR 2 c) = F c} = 2
  let e : {F : ZMod 2 × ZMod 2 → Bool // ∀ c, F (cellR 2 c) = F c} ≃ Bool :=
    { toFun := fun F => F.val (0, 0)
      invFun := fun b => ⟨fun _ => b, fun _ => rfl⟩
      left_inv := by
        intro F
        apply Subtype.ext
        funext ⟨x, y⟩
        have h10 : F.val (1, 0) = F.val (0, 0) := r00 ▸ F.property (0, 0)
        have h11 : F.val (1, 1) = F.val (1, 0) := r10 ▸ F.property (1, 0)
        have h01 : F.val (0, 1) = F.val (1, 1) := r11 ▸ F.property (1, 1)
        change F.val (0, 0) = F.val (x, y)
        fin_cases x <;> fin_cases y
        · rfl
        · exact (h01.trans (h11.trans h10)).symm
        · exact h10.symm
        · exact (h11.trans h10).symm
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e]
  decide

example : Fintype.card Bool ^ (2 ^ 2 / 4 : ℕ) = 2 := by decide

example : fixedTilingCount (cellR 2) (1 : Equiv.Perm Bool) = 2 := by
  rw [squareGrid_r_even 2 1 (by simp) (by decide)]
  decide
