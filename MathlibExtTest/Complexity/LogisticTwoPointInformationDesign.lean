/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LogisticTwoPointInformationDesign
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example : ∃ c > (0 : ℝ), let w := fun t => 1 / (2 * (1 + cosh t))
    let x := fun i : Bool => if i then c else -c
    (∑ i, (1 / 2 : ℝ) * w (x i)) * (∑ i, (1 / 2 : ℝ) * w (x i) * x i ^ 2) -
      (∑ i, (1 / 2 : ℝ) * w (x i) * x i) ^ 2 = c ^ 2 * w c ^ 2 := by
  obtain ⟨c, pc, _, opt⟩ := logistic_two_point_information_design
  refine ⟨c, pc, ?_⟩; intro w x
  apply (opt (fun _ : Bool => (1 / 2 : ℝ)) x (by intro i; norm_num) (by
    norm_num [Fintype.sum_bool])).2.mpr
  refine ⟨fun i _ => ?_, ?_⟩
  · cases i <;> simp [x, abs_of_pos pc]
  · simp [x]
