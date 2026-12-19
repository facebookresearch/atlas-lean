/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RobustDelayedBackupPrices
import Mathlib.Tactic

-- Price the job directly by its first-tick recursion: with both copies running,
-- only a double miss repeats; before launch, a miss leads to the next stage.
private def cost (a b : ℚ) : ℕ → ℚ
  | 0 => 7/10+1/(1-a*b)
  | n+1 => 1+a*cost a b n
private def same (n : ℕ) := (cost (1/3) (1/3) n+cost (2/3) (2/3) n)/2
private def independent (n : ℕ) := (same n)/2+(cost (1/3) (2/3) n+cost (2/3) (1/3) n)/4

example : same 1<same 0 ∧ same 1<same 2 ∧ same 1<9/4 ∧ independent 1<same 1 := by
  norm_num [same,independent,cost]
