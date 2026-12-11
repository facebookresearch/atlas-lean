/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.PowerBranching
import Mathlib.Tactic.NormNum

@[expose] public section

open Real Set PowerBranching

example {y : ℝ → ℝ} (h0 : y 0 = 1) (hp : ∀ s ∈ Ici (0 : ℝ), 0 < y s)
    (h : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt y (-(1 / 2) * y s ^ (2 : ℝ)) (Ici 0) s) :
    y 2 = 1 / 2 := by
  have he := critical_solution (d := 1) (C := 1 / 2) (by norm_num) h0 hp
    (by norm_num at h ⊢; exact h) (t := 2) (by norm_num)
  norm_num at he ⊢
  exact he

example : deriv (deriv (fun z : ℝ => (1 + 4 * z) ^ (-2 : ℝ))) 0 = 96 := by
  rw [second_deriv_affine_power (-2) 4 0 (by norm_num)]
  norm_num
