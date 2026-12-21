/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Order.Monotone.AdjacentSeparation

/-! # Checks for threshold separation on a finite chain -/

-- Adjacent separations are 0, 4, 0: the strict lower endpoint matters.
private def stepKey (t : ℕ) (i : Fin 4) : ℕ := if 4 ≤ t then 0 else i.val / 2

private def separation (i j : Fin 4) : ℕ := if i.val / 2 = j.val / 2 then 0 else 4

private theorem testRange (i j : Fin 4) (h : i ≤ j) :
    separation i j = (Finset.Ioc i j).sup (fun r => separation ⟨r.val - 1, by omega⟩ r) := by
  apply Fin.separation_eq_sup_adjacent stepKey _ _ _ h
  · intro t a b hab
    by_cases ht : 4 ≤ t
    · simp [stepKey, ht]
    · simpa [stepKey, ht] using Nat.div_le_div_right (show a.val ≤ b.val from hab)
  · intro a b t
    by_cases ht : 4 ≤ t <;> by_cases he : a.val / 2 = b.val / 2 <;> simp [stepKey, separation, *]

example : separation 0 3 = 4 ∧ separation 2 3 = 0 ∧ separation 3 3 = 0 := by decide
