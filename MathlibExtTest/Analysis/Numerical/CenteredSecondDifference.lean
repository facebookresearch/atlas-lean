/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import MathlibExt.Analysis.Numerical.CenteredSecondDifference

open Set MathlibExt.Analysis.Numerical

-- At zero the quartic stencil is exactly `2h²`, while its fourth derivative is `24`.
-- Thus both the sign and the coefficient of the remainder are sharp for every positive step.
example (h : ℝ) (hh : 0 < h) : ∃ ξ ∈ Ioo (-h) h,
    (h ^ 4 + (-h) ^ 4) / h ^ 2 = h ^ 2 / 12 * iteratedDeriv 4 (fun t : ℝ ↦ t ^ 4) ξ := by
  have hs : ContDiff ℝ 4 (fun t : ℝ ↦ t ^ 4) := contDiff_id.pow 4
  obtain ⟨ξ, hξ, heq⟩ := exists_centered_second_difference_eq (x := 0) hh hs.contDiffOn
  refine ⟨ξ, by simpa using hξ, ?_⟩
  simpa [iteratedDeriv_pow, Nat.descFactorial] using heq

-- For the quintic on `[-1, 3]`, the fourth derivative is `120ξ` and not constant.
-- The formula determines the witness: it must be the midpoint `1`.
example : ∃ ξ ∈ Ioo (-1 : ℝ) 3, ξ = 1 := by
  have hs : ContDiff ℝ 4 (fun t : ℝ ↦ t ^ 5) := contDiff_id.pow 5
  obtain ⟨ξ, hξ, heq⟩ := exists_centered_second_difference_eq (x := 1) (h := 2)
    (by norm_num) hs.contDiffOn
  refine ⟨ξ, by norm_num at hξ ⊢; exact hξ, ?_⟩
  norm_num [iteratedDeriv_pow, Nat.descFactorial] at heq
  linarith
