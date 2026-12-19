/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.InverseNoiseUniformAmplification
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (n : ℕ) (g : BoolCube n → ℝ) (x : BoolCube n) (bounded : ∀ y, |g y| ≤ 1) :
    |boolNoiseOp (-2) g x| ≤ (2:ℝ)^n := by
  have h := (inverse_noise_uniform_amplification n (-1/2) (by norm_num) (by norm_num)).2.2
    (show |boolNoiseOp (1/(-1/2)) g x| ∈ _ from ⟨g,x,bounded,rfl⟩)
  norm_num at h
  exact h

-- The full parity attains the bound: at `r = 1/2` in dimension three the value is `2^3`.
example : |boolNoiseOp (1/(1/2 : ℝ)) (cubeChi 3 univ) (fun _ => true)| = |1/(1/2 : ℝ)|^3 := by
  rw [boolNoiseOp_cubeChi]; simp [cubeChi]

-- Dimension zero: the largest amplification is `|1/r|^0 = 1`, here at `r = 1/2`.
example : IsGreatest {v : ℝ | ∃ (g : BoolCube 0 → ℝ) (x : BoolCube 0),
    (∀ y, |g y| ≤ 1) ∧ v = |boolNoiseOp (1/(1/2 : ℝ)) g x|} 1 := by
  simpa using (inverse_noise_uniform_amplification 0 (1/2) (by norm_num) (by norm_num)).2
