/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.LaplaceRenewal

@[expose] public section

open ProbabilityTheory MeasureTheory Real

-- For a unit lifetime, the level 1/2 is reached at log 2.
example : mgf (fun _ : Unit => (1 : ℝ)) (Measure.dirac ()) (-log 2) = 1 / 2 := by
  simp [mgf, exp_neg, exp_log (show (0 : ℝ) < 2 by norm_num), one_div]

-- The index starts at the first birth: for L = 1/4 the sum is 1/2, not 2.
example : HasSum (fun n : ℕ => 2 ^ n * (1 / 4 : ℝ) ^ (n + 1)) (1 / 2 : ℝ) := by
  convert hasSum_binary_renewal_of_geometric (a := fun n => (1 / 4 : ℝ) ^ (n + 1))
    (A := 1) (L := 1 / 4) (r := fun _ => 0) (R := 0) (by simp) (by norm_num) (by norm_num)
    (by simp) using 1 <;> norm_num
