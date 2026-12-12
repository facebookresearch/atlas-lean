/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.JacobiFlowSquaredBessel
import MathlibExt.Probability.Distributions.BinaryDirichlet

open JacobiFlow Set ProbabilityTheory

example : drift (-1) 3 (1 / 4) = -(3 / 2) := by norm_num [drift]

example : (min (2 : ℝ) 4 - 2 / 8 * 4 - 4 / 8 * 2 + 2 / 8 * (4 / 8) * 8) / 8 = 1 / 8 := by
  rw [ratio_covariance (by norm_num) (by norm_num)]
  norm_num

example : eve (fun _ _ v ↦ if v < 1 / 3 then 0 else 1) 2 ≤ 1 / 3 := by
  apply eve_le_of_hit (x := 0) (by constructor <;> norm_num) (by norm_num)
  simp

example : (betaMeasure 1 (4 / 2)).map (fun x ↦ 1 - x) = betaMeasure (4 / 2) 1 :=
  map_one_sub_betaMeasure ..

example : stepSum true false 0 0 0 1 (fun t a (_ : Unit) ↦ t * a)
    (fun _ _ ↦ 1 / 2) 0 () = 1 := by
  norm_num [stepSum, atBoundary, grid, drift, Finset.sum_range_succ]

example : eve (fun _ _ _ ↦ 0) 0 = 1 := by
  have h : {_v : Icc (0 : ℝ) 1 | ∃ x : ℝ, x < 0 ∧ (0 : ℝ) = 1} = ∅ := by ext; simp
  rw [eve, h, sInf_empty]
  rfl
