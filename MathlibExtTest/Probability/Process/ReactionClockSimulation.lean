/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ReactionClockSimulationPath
import Mathlib.Tactic.NormNum

open scoped NNReal ENNReal

namespace ProbabilityTheory.ReactionFrozenStep.Test

-- Even a path with no events can run out of its operational clock budget.
example : (simulate (ι := Unit) (E := ℕ) (fun _ _ ↦ 0) (fun _ _ ↦ 1)
    (fun _ ↦ 1) 0 2 1).2.1 () = 2 := by
  have hread (t : ℝ≥0) : PoissonProcess.readAt ((fun _ ↦ 0), t) = 0 :=
    PoissonProcess.readAt_eq_apply IsRightContinuous.const t
  have hwait : waitTime (fun _ ↦ 0) 0 1 = ∞ := by
    simp [waitTime, hread, PoissonProcess.threshold]
  simpa [simulate, advance, stepLength, delay, hwait] using
    (ENNReal.toNNReal_coe (2 : ℝ≥0))

end ProbabilityTheory.ReactionFrozenStep.Test
