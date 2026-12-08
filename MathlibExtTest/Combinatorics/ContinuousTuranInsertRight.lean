/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ContinuousTuranInsertRight

/-! # Two-point example for the rightmost-point Turán bound -/

namespace MathlibExtTest.Combinatorics.ContinuousTuranInsertRight

open MetaMathlibExt

-- Starting from a singleton, the bound for a second point exactly `c` units to its right
-- is `c * n`, with no contribution from the original pattern.
example {c n : ℝ} (hc : 0 < c) (hn : 0 < n) :
    opx n ({(c, 0), (0, 0)} : Set (ℝ × ℝ)) ≤ c * n := by
  have h := opx_insert_point_le (P := {(0, 0)}) (x₀ := 0) (y₀ := 0)
    (by simp) (by
      intro p hp
      rcases Set.mem_singleton_iff.mp hp with rfl
      exact le_rfl) hc hn
  simpa only [zero_add, (osat_singleton_and_opx_singleton n (0, 0)).2] using h

end MathlibExtTest.Combinatorics.ContinuousTuranInsertRight
