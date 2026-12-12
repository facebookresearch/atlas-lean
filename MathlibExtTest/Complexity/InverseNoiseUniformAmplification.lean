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
