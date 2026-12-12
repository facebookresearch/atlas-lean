/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.InverseExpertTrace
import Mathlib.Tactic

open MathlibExt.GameTheory.InverseExpertTrace

example : Explains 1 0 (fun _ _ : ℕ => (1 : ℝ)) (fun _ _ => 1) := by
  intro t _; exact ⟨fun _ => ⟨zero_le_one, le_rfl⟩, 1, by norm_num, by simp⟩
