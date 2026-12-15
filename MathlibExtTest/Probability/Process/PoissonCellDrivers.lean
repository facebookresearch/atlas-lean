/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonCellDrivers
import Mathlib.Tactic.NormNum

open scoped NNReal

namespace ProbabilityTheory.PoissonCellDriversTest

-- If the right component is faster and only its residual fires, only its count increases.
example :
    let w : Fin 3 × Unit → ℝ≥0 → ℕ := fun i t ↦ if i.1 = 2 ∧ 1 ≤ t then 1 else 0
    commonCellDrivers (fun _ ↦ 1) (fun _ ↦ 2) 1 w () 1 = 0 ∧
      commonCellDrivers (fun _ ↦ 1) (fun _ ↦ 2) 1 w () 2 = 1 := by
  have hh : (1 : ℝ≥0) ≤ 2 - 1 := by
    rw [← one_add_one_eq_two, add_tsub_cancel_left]
  norm_num [commonCellDrivers, PoissonProcess.appendCount, hh]

end ProbabilityTheory.PoissonCellDriversTest
