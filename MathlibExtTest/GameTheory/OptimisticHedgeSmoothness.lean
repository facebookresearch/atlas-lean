/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.OptimisticHedgeSmoothness

/-!
# Tests for the higher-order smoothness of Optimistic Hedge

* In matching pennies with losses in `[0, 1]`, played by Optimistic Hedge, every finite difference
  of order `h ≤ log T` with `h ≤ t ≤ T - h` obeys the bound.
* The losses of round `0` are `0` and the strategies of round `1` are uniform.
-/

namespace MathlibExtTest.GameTheory.OptimisticHedgeSmoothness

open MathlibExt.GameTheory.OptimisticHedgeSmoothness

/-- Matching pennies with losses in `[0, 1]`: player `0` loses when the actions differ. -/
def pennies : Fin 2 → (Fin 2 → Fin 2) → ℝ := fun i s =>
  if i = 0 then (if s 0 = s 1 then 0 else 1) else (if s 0 = s 1 then 1 else 0)

theorem pennies_mem (i : Fin 2) (s : Fin 2 → Fin 2) : 0 ≤ pennies i s ∧ pennies i s ≤ 1 := by
  unfold pennies
  split_ifs <;> norm_num

example : ∃ (c : ℝ) (C : ℕ), 0 < c ∧ 0 < C ∧ ∀ (T : ℕ) (η : ℝ), 1 ≤ T → 0 < η →
    η ≤ c / (2 * (Real.log T + 3)) → ∀ (h t : ℕ), (h : ℝ) ≤ Real.log T → 1 ≤ t → h ≤ t →
      t + h ≤ T → ∀ i (a : Fin 2),
        |(fwdDiff 1)^[h] (fun τ => (optimisticHedgeRun (A := fun _ => Fin 2) pennies η τ).2 i a) t|
          ≤ ((C : ℝ) * 2 * η) ^ h * ((h + 1 : ℕ) : ℝ) ^ (C * (h + 1)) := by
  obtain ⟨c, C, hc, hC, hall⟩ := abs_fwdDiff_iter_optimisticHedge_loss_le.{0, 0}
  refine ⟨c, C, hc, hC, fun T η hT hη hηc h t hlog ht1 hht htT i a => ?_⟩
  have := hall (ι := Fin 2) (A := fun _ => Fin 2) pennies pennies_mem T η hT hη
    (by simpa using hηc) h t hlog ht1 hht htT i a
  simpa using this

example (η : ℝ) (i : Fin 2) (a : Fin 2) :
    (optimisticHedgeRun (A := fun _ => Fin 2) pennies η 0).2 i a = 0 ∧
      (optimisticHedgeRun (A := fun _ => Fin 2) pennies η 0).1 i a = 1 / 2 := by
  simp [optimisticHedgeRun]

end MathlibExtTest.GameTheory.OptimisticHedgeSmoothness
