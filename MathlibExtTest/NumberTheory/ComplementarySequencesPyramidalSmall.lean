/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.ComplementarySequencesPyramidalSmall

/-!
# Tests for the two-case pyramidal formula
-/

open MetaMathlibExt

-- Count the missing positive integers between the tetrahedral numbers 1 and 4, without
-- using either two-case formula.
example :
    let f := fun j : ℕ => j * (j + 1) * (j + 2) / 6
    nthNonValue f 1 = 2 ∧ nthNonValue f 2 = 3 := by
  let f (j : ℕ) : ℕ := j * (j + 1) * (j + 2) / 6
  have hgap (m : ℕ) (_ : 1 ≤ m) : f m + m ≤ f (m + 1) := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 6)).2
    calc
      (f m + m) * 6 = f m * 6 + m * 6 := Nat.add_mul ..
      _ ≤ m * (m + 1) * (m + 2) + m * 6 :=
        Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
      _ ≤ m * (m + 1) * (m + 2) + m * 6 + (3 * m ^ 2 + 3 * m + 6) :=
        Nat.le_add_right _ _
      _ = (m + 1) * (m + 1 + 1) * (m + 1 + 2) := by ring
  have result := nthNonValue_eq_two_step f (by decide) hgap
  exact ⟨(result 1 (by decide)).trans (by decide), (result 2 (by decide)).trans (by decide)⟩

-- At k = 3, the first index takes the n + s branch, and the second is exactly at the cutoff.
example :
    let s := Nat.nthRoot 3 6
    s = 1 ∧ 6 > s * (s - 1) * (s + 4) := by decide

example :
    let s := Nat.nthRoot 3 12
    s = 2 ∧ 12 = s * (s - 1) * (s + 4) := by decide

-- A client uses the formula at the upper endpoint k = 5.
example : nthNonValue (fun j => j * (j + 1) * (3 * j + 5 - 5) / 6) 1 = 2 :=
  (nthNonValue_pyramidal_two_case 5 (by decide) (by decide) 1 (by decide)).trans (by decide)
