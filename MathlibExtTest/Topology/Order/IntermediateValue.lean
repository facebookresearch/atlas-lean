/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Order.IntermediateValue
import Mathlib.Tactic.NormNum

/-!
# Tests for `MathlibExt.Topology.Order.IntermediateValue`
-/

namespace MathlibExtTest.Topology.Order.IntermediateValue

open Set

-- `u ↦ u²` on `[0, 2]` first reaches `1` at `1`: the time the lemma gives is `1`, and before it
-- the square stays below `1`.
example : ∃ s ∈ Icc (0 : ℝ) 2, s ^ 2 = 1 ∧ ∀ u ∈ Ico 0 s, u ^ 2 < 1 :=
  ContinuousOn.exists_first_eq (by norm_num) (continuous_pow 2).continuousOn (by norm_num)
    (by norm_num)

example (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 2) (h : s ^ 2 = 1) : s = 1 := by
  nlinarith [hs.1]

-- The first time can be the right end point: `u ↦ u` on `[0, 1]` first reaches `1` at `1`.
example : ∃ s ∈ Icc (0 : ℝ) 1, s = 1 ∧ ∀ u ∈ Ico 0 s, u < 1 :=
  ContinuousOn.exists_first_eq (g := id) (by norm_num) continuous_id.continuousOn (by norm_num)
    le_rfl

-- On `[1, 3]`, `u ↦ (u - 1)²` starts at `0`, first reaches `1` at `2` and ends at `4`.
example : ∃ s ∈ Icc (1 : ℝ) 3, (s - 1) ^ 2 = 1 ∧ ∀ u ∈ Ico 1 s, (u - 1) ^ 2 < 1 :=
  ContinuousOn.exists_first_eq (g := fun u => (u - 1) ^ 2) (by norm_num)
    (by fun_prop) (by norm_num) (by norm_num)

end MathlibExtTest.Topology.Order.IntermediateValue
