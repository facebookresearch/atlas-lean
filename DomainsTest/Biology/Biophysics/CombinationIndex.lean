/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biophysics.CombinationIndex
import Mathlib.Tactic.NormNum

/-! Tests for the combination index of a two-drug combination. -/

namespace MathlibExtTest.Biology.Biophysics.CombinationIndex

open MathlibExt.Biology.Biophysics.CombinationIndex

/-- Doses `1` and `2` against single-agent doses `2` and `4` give index `1`. -/
example : combinationIndex (fun j _ => if j = 0 then 2 else 4) (fun j => if j = 0 then 1 else 2) 0
    = 1 := by
  norm_num [combinationIndex]

/-- Half of each single-agent dose gives index `1`, a dose-additive mixture. -/
example (y : ℝ) : combinationIndex (fun _ _ => 3) (fun _ => 3 / 2) y = 1 := by
  norm_num [combinationIndex]

/-- A zero single-agent dose contributes zero, by the convention `x / 0 = 0`. -/
example : combinationIndex (fun _ _ => 0) (fun _ => 5) 1 = 0 := by
  simp [combinationIndex]

end MathlibExtTest.Biology.Biophysics.CombinationIndex
