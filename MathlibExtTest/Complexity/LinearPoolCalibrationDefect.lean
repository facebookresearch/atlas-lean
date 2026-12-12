/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LinearPoolCalibrationDefect
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] (w y : I → ℝ) (pw : ∀ x, 0 < w x) (p : Bool → I → ℝ)
    (cal : ∀ j (g : ℝ → ℝ), (∑ x, w x * ((y x - p j x) * g (p j x))) = 0)
    (z : I) (disagree : p false z ≠ p true z) :
    let M := fun x => ∑ j : Bool, (1/2 : ℝ) * p j x
    ∃ g : ℝ → ℝ, (∑ x, w x * ((y x - M x) * g (M x))) ≠ 0 := by
  intro M; by_contra! pooled
  have cert := linear_pool_calibration_defect w pw (fun _ : Bool => 1/2)
    (by intro; norm_num) (by norm_num [Fintype.sum_bool]) y p cal
  have same := cert.2.1.mp pooled
  exact disagree ((same false z).trans (same true z).symm)
