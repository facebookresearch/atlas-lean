/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ParkingInitialDescents
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Parking functions with all but the last possible descent

At length `m + 2`, prescribing the initial `m` descents gives `(m + 1)(m + 4)/2`
words, in contrast with the unique completely decreasing word. At length four the
intermediate case gives nine words; we also count them directly.
-/

namespace MetaMathlibExt.ParkingInitialDescentsTest

private def desc {n : ℕ} (f : Fin n → Fin n) : Finset ℕ :=
  (Finset.univ.filter (fun i ↦ ∃ j, j.val = i.val + 1 ∧ f j < f i)).image (fun i ↦ i.val + 1)

private def words (n k : ℕ) := (Finset.univ.filter (IsParkingFunction n)).filter
  (fun f ↦ desc f = Finset.Icc 1 k)

example (m : ℕ) : 2 * ((words (m + 2) m).card : ℚ) = ((m : ℚ) + 1) * (m + 4) := by
  have h := parkingFunction_descentSet_initial_card (m + 2) m (by omega) (by omega)
  change ((words (m + 2) m).card : ℚ) = _ at h
  rw [h, Nat.choose_symm_add, show 2 * (m + 2) - m = m + 4 by omega,
    show m + 2 - m - 1 = 1 by omega, Nat.choose_one_right]
  have two : 2 * (m + 2).choose 2 = (m + 2) * (m + 1) := by
    rw [mul_comm 2]
    simpa only [Nat.choose_one_right] using (Nat.add_one_mul_choose_eq (m + 1) 1).symm
  have rat : 2 * (((m + 2).choose 2 : ℕ) : ℚ) = ((m : ℚ) + 2) * (m + 1) := by exact_mod_cast two
  push_cast
  have nz : (m : ℚ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
  field_simp [nz]
  linear_combination ((m : ℚ) + 4) * rat

-- All four exact initial sets, including the empty one; no appeal to the formula.
example : (words 4 0).card = 14 ∧ (words 4 1).card = 21 ∧
    (words 4 2).card = 9 ∧ (words 4 3).card = 1 := by decide

end MetaMathlibExt.ParkingInitialDescentsTest
