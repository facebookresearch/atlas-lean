/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.List.Infix
import MathlibExt.Combinatorics.Enumerative.TribonacciWythoffExistsFibternaryMultiple

/-! # Tests for Fibternary multiples -/

namespace MetaMathlibExt.exists_fibternary_multiple

private abbrev IsFibternary (m : ℕ) : Prop :=
  (∀ e ∈ Nat.digits 3 m, e ≤ 1) ∧ ¬ [1, 1] <:+: Nat.digits 3 m

-- The theorem gives a Fibternary multiple of `7`.
example : ∃ m, 0 < m ∧ 7 ∣ m ∧ IsFibternary m :=
  exists_fibternary_multiple 7 (by decide)

-- `10 = 101₃` is a Fibternary multiple of `5`, while `4 = 11₃` has two adjacent ones and
-- `2 = 2₃` has a digit `2`.
example : IsFibternary 10 ∧ 5 ∣ 10 := by decide

example : ¬ IsFibternary 4 := by decide

example : ¬ IsFibternary 2 := by decide

-- The only multiple of `0` is `0`, which is not positive, so the hypothesis `0 < n` is needed.
example : ¬ ∃ m, 0 < m ∧ 0 ∣ m ∧ IsFibternary m := by
  rintro ⟨m, hm, h0, -⟩
  rw [zero_dvd_iff] at h0
  omega

end MetaMathlibExt.exists_fibternary_multiple
