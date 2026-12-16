/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksKSaturatedCountZeroOfEven
import Mathlib.Tactic.NormNum

/-!
# Tests for the number of optimal 2-regular simple stacks on an even number of vertices
-/

namespace DomainsTest.Biology.ComputationalBiology.SaturatedRegularSimpleStacksKSaturatedCountZeroOfEven

open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks
open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksKSaturatedCountZeroOfEven

/-- On `4` vertices there are `3` optimal 2-regular simple stacks: $4 \cdot 6 / 8 = 3$. -/
example : (kSaturatedCount 0 4 : ℚ) = 3 := by
  rw [kSaturatedCount_zero_of_even 4 ⟨2, rfl⟩ (by omega)]
  norm_num

/-- On `6` vertices there are `6` optimal 2-regular simple stacks: $6 \cdot 8 / 8 = 6$. -/
example : (kSaturatedCount 0 6 : ℚ) = 6 := by
  rw [kSaturatedCount_zero_of_even 6 ⟨3, rfl⟩ (by omega)]
  norm_num

/-- The count on `4` vertices as a natural number. -/
example : kSaturatedCount 0 4 = 3 := by
  have h : (kSaturatedCount 0 4 : ℚ) = 3 := by
    rw [kSaturatedCount_zero_of_even 4 ⟨2, rfl⟩ (by omega)]
    norm_num
  exact_mod_cast h

/-- Triangular form: on `2 * m` vertices with `m ≥ 1` there are `m * (m + 1) / 2` optimal
2-regular simple stacks. -/
example (m : ℕ) (hm : 1 ≤ m) : (kSaturatedCount 0 (2 * m) : ℚ) = m * (m + 1) / 2 := by
  have h := kSaturatedCount_zero_of_even (2 * m) ⟨m, by ring⟩ (by omega)
  rw [h]
  push_cast
  ring

end DomainsTest.Biology.ComputationalBiology.SaturatedRegularSimpleStacksKSaturatedCountZeroOfEven
