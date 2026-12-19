/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.FixedPoints.FairIteration
import Mathlib.Data.Fin.Basic

namespace Order

private def raise (b : Bool) (x : Fin 3) : Fin 3 := if b then 2 else max x 1

private theorem raise_monotone (b : Bool) : Monotone (raise b) := by
  cases b
  · exact fun _ _ h ↦ max_le_max_right _ h
  · exact fun _ _ _ ↦ le_rfl

private theorem raise_inflationary (b : Bool) (x : Fin 3) : x ≤ raise b x := by
  cases b
  · exact le_max_left _ _
  · have hx := x.isLt
    change x.val ≤ 2
    omega

private def alternate (n : ℕ) : Bool := n % 2 == 1

example : ∃ r < 3, ∃ value : Fin 3,
    (∀ n ≥ 2 * r, scheduledIterate raise alternate 0 n = value) ∧
    IsLeast {x | (0 : Fin 3) ≤ x ∧ ∀ b, raise b x = x} value := by
  have cover (r : ℕ) (b : Bool) : ∃ k, 2 * r ≤ k ∧ k < 2 * (r + 1) ∧ alternate k = b := by
    cases b
    · exact ⟨2 * r, le_rfl, by omega, by simp [alternate, show (2 * r) % 2 = 0 by omega]⟩
    · exact ⟨2 * r + 1, by omega, by omega,
        by simp [alternate, show (2 * r + 1) % 2 = 1 by omega]⟩
  simpa using scheduledIterate_stabilizes_of_coveringRounds raise alternate 0 raise_monotone
    raise_inflationary (2 * ·) (fun _ _ h ↦ Nat.mul_le_mul_left _ h) cover

private def delayed (n : ℕ) : Bool := decide (4 ≤ n)

-- An individual plateau before the second map is scheduled does not imply stability.
example : scheduledIterate raise delayed (0 : Fin 3) 1 = scheduledIterate raise delayed 0 2 ∧
    scheduledIterate raise delayed (0 : Fin 3) 2 ≠ scheduledIterate raise delayed 0 5 := by
  decide

end Order
