/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HyperLeonardoPRec
import MathlibExt.NumberTheory.LeonardoPHyperSplit
import Mathlib.Tactic.NormNum

/-!
# Tests for the incomplete and hyper decomposition of Leonardo `p`-numbers
-/

open MetaMathlibExt MathlibExt.NumberTheory.LeonardoPWanted

private theorem leonardo_two : leonardoPK 1 1 2 = 3 := by
  rw [show leonardoPK 1 1 2 = leonardoPK 1 1 1 + leonardoPK 1 1 0 + 1 from
    leonardoPK_recurrence 1 1 0, leonardoPK_of_le 1 1 1 le_rfl,
    leonardoPK_of_le 1 1 0 (by decide)]
  norm_num

-- At the first admissible indices `p = 1`, `n = 2`, `k = 1`, the recurrence gives `L₄ = 9`.
example : leonardoPK 1 1 4 = 9 := by
  have h₃ : leonardoPK 1 1 3 = leonardoPK 1 1 2 + leonardoPK 1 1 1 + 1 :=
    leonardoPK_recurrence 1 1 1
  have h₄ : leonardoPK 1 1 4 = leonardoPK 1 1 3 + leonardoPK 1 1 2 + 1 :=
    leonardoPK_recurrence 1 1 2
  rw [h₄, h₃, leonardo_two, leonardoPK_of_le 1 1 1 le_rfl]
  norm_num

-- The incomplete part has cutoff zero: only the all-square tiling contributes.
example : incompleteLeonardoP 1 4 0 = 1 := incompleteLeonardoP_zero 1 4

-- The order-one hyper part is `1 + L₁ + L₂ = 5` by the hyper recurrence.
example : hyperLeonardoP 1 2 1 = 5 := by
  obtain ⟨hstep, hbase⟩ := hyperLeonardoP_rec 1 (by decide)
  have h₂ : hyperLeonardoP 1 2 1 = hyperLeonardoP 1 1 1 + hyperLeonardoP 1 2 0 :=
    hstep 2 1 (by decide) (by decide)
  have h₁ : hyperLeonardoP 1 1 1 = hyperLeonardoP 1 0 1 + hyperLeonardoP 1 1 0 :=
    hstep 1 1 (by decide) (by decide)
  rw [h₂, h₁, hyperLeonardoP_zero_left, hbase 1, hbase 2, leonardo_two,
    leonardoPK_of_le 1 1 1 le_rfl]
  norm_num

example : (1 : ℤ) * ((3 : ℕ).choose 1 : ℤ) = 3 := by
  norm_num [Nat.choose_one_right]

-- A client can recover the ordinary value from the hyper part and the two corrections.
example : leonardoPK 1 1 4 = incompleteLeonardoP 1 4 0 + hyperLeonardoP 1 2 1 + 3 := by
  have h := leonardoPK_eq_incomplete_add_hyper 1 2 1 (by decide) (by decide) (by decide)
  norm_num [Nat.choose_one_right] at h
  exact h
