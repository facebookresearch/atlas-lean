/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.EmpiricalEnsembleCdfOptimum
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let F : Fin 2 → ℝ := ![1/5,1]
    let z := fun f : ℝ => (2*f-1/2)/(2-1)
    let Y := fun i => min 1 (max 0 (z (F i)))
    Y≠F := by
  intro F z Y
  have mono : Monotone F := by intro i j ij; fin_cases i <;> fin_cases j <;> norm_num [F] at *
  have h := empirical_ensemble_cdf_optimum 1 2 (by decide) F
    (by intro i; fin_cases i <;> norm_num [F]) mono (by norm_num [F,Fin.last])
  intro same; have row := (h.2.2.1.mp (by simpa [Y,z] using same)) 0
  norm_num [F] at row
