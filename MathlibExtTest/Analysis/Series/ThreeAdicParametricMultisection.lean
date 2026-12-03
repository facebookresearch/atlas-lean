/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Analysis.Series.ThreeAdicParametricMultisection

/-!
# Tests for parametric 3-adic multisection
-/

open MetaMathlibExt

private noncomputable def coefficient (n : ℕ) : ℂ :=
  if n ≤ 3 then (n : ℂ) else 0

private def activePairs : Finset (ℕ × ℕ) := {(0, 0), (1, 0)}

private theorem coefficient_eq_zero_off_pairs (r : ℕ) (hr : 0 < r) (x : ℕ × ℕ)
    (hx : x ∉ activePairs) : coefficient ((3 * x.2 + r) * 3 ^ x.1) = 0 := by
  have hbound : 3 < (3 * x.2 + r) * 3 ^ x.1 := by
    by_cases hn : x.2 = 0
    · have hj : 2 ≤ x.1 := by
        simp [activePairs, Prod.ext_iff, hn] at hx
        omega
      have hp : 9 ≤ 3 ^ x.1 := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hj
      have hle := Nat.le_mul_of_pos_left (3 ^ x.1) (show 0 < 3 * x.2 + r by omega)
      omega
    · have hp : 0 < (3 : ℕ) ^ x.1 := Nat.pow_pos (by decide)
      have hle := Nat.le_mul_of_pos_right (3 * x.2 + r) hp
      omega
  simp [coefficient, not_le.mpr hbound]

-- With q = 3, the two nonzero residues give 2 and 1 in row (0, 0).
-- Index 3 contributes -6 in row (0, 0) and 9 in row (1, 0).
example :
    (∑' x : ℕ × ℕ, ((3 : ℂ) ^ x.1 *
        (coefficient ((3 * x.2 + 2) * 3 ^ x.1) + coefficient ((3 * x.2 + 1) * 3 ^ x.1)) -
      (3 : ℂ) ^ x.1 * (3 - 1) * coefficient ((3 * x.2 + 3) * 3 ^ x.1))) = 6 := by
  rw [tsum_eq_sum (s := activePairs)]
  · norm_num [activePairs, coefficient, Finset.sum_insert]
  · intro x hx
    simp [coefficient_eq_zero_off_pairs 2 (by decide) x hx,
      coefficient_eq_zero_off_pairs 1 (by decide) x hx,
      coefficient_eq_zero_off_pairs 3 (by decide) x hx]

-- Compute the unweighted sum separately: only 1, 2 and 3 contribute.
example : (∑' m : ℕ, coefficient (m + 1)) = 6 := by
  rw [tsum_eq_sum (s := Finset.range 3)]
  · norm_num [Finset.sum_range_succ, coefficient]
  · intro m hm
    have h : ¬m + 1 ≤ 3 := by
      simp only [Finset.mem_range, not_lt] at hm
      omega
    simp [coefficient, h]

-- A client of the public theorem with nonzero summands in all three families.
example :
    (∑' x : ℕ × ℕ, ((3 : ℂ) ^ x.1 *
        (coefficient ((3 * x.2 + 2) * 3 ^ x.1) + coefficient ((3 * x.2 + 1) * 3 ^ x.1)) -
      (3 : ℂ) ^ x.1 * (3 - 1) * coefficient ((3 * x.2 + 3) * 3 ^ x.1))) =
      ∑' m : ℕ, coefficient (m + 1) := by
  apply tsum_threeAdic_parametric_multisection
  all_goals
    apply summable_of_ne_finset_zero (s := activePairs)
    intro x hx
  · simp [coefficient_eq_zero_off_pairs 2 (by decide) x hx]
  · simp [coefficient_eq_zero_off_pairs 1 (by decide) x hx]
  · simp [coefficient_eq_zero_off_pairs 3 (by decide) x hx]
