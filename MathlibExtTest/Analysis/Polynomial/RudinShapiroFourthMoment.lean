/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.RudinShapiroFourthMoment
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace RudinShapiroFourthMomentTest
open Polynomial Real

private noncomputable def P : ℕ → ℂ[X]
  | 0 => 1
  | n + 1 => (P n).comp (X ^ 2) + X * (P n).comp (-(X ^ 2))

private lemma rule (n : ℕ) (z : ℂ) : (P (n + 1)).eval z =
    (P n).eval (z ^ 2) + z * (P n).eval (-(z ^ 2)) := by simp [P, eval_comp]

-- The sign of the alternating correction differs at these adjacent depths.
example : circleAverage (fun z : ℂ ↦ ‖1 + z‖ ^ 4) 0 1 = 6 := by
  have h := rudin_shapiro_fourth_moment P rfl rule 1
  norm_num [P, eval_comp] at h; exact h

example : circleAverage (fun z : ℂ ↦ ‖1 + z + z ^ 2 - z ^ 3‖ ^ 4) 0 1 = 20 := by
  have ev (z : ℂ) : (P 2).eval z = 1 + z + z ^ 2 - z ^ 3 := by
    norm_num [P, eval_comp]; ring
  have h := rudin_shapiro_fourth_moment P rfl rule 2
  norm_num [ev] at h; exact h

example : circleAverage (fun z ↦ ‖(P 3).eval z‖ ^ 4) 0 1 = 88 := by
  have h := rudin_shapiro_fourth_moment P rfl rule 3
  norm_num at h; exact h

end RudinShapiroFourthMomentTest
