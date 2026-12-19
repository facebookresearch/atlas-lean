/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.VariableMajoritySignal
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example : ¬∃ e > (0 : ℝ), ∀ n, e ≤ Nat.rec (1 : ℝ)
    (fun _ x => (2/3 : ℝ) * (2 * (((1+x)/2)^3 + 3*((1+x)/2)^2*(1-(1+x)/2)) - 1)) n := by
  have h := (variable_majority_signal 1 (by constructor <;> norm_num) (fun _ => 2/3)
    (by intro j; constructor <;> norm_num)).2
  intro survive; obtain ⟨C, bound⟩ := h.mp survive
  obtain ⟨n, big⟩ := exists_nat_gt C
  have b := bound n; norm_num at b; linarith
