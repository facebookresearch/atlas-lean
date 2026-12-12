/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.EmpiricalEntropyBallThreshold
import MathlibExt.InformationTheory.InformationMeasures
import Mathlib.Tactic.Linarith

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal
open InformationTheory

namespace EmpiricalEntropyBallTest

local instance : MeasurableSpace (Option Bool) := ⊤
local instance : MeasurableSingletonClass (Option Bool) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

private noncomputable def two : PMF (Option Bool) :=
  (PMF.uniformFintype Bool).map some

private theorem masses (a : Option Bool) :
    two.toMeasure.real {a} = if a.isSome then (2 : ℝ)⁻¹ else 0 := by
  rw [toMeasure_real_singleton]
  cases a with
  | none =>
    simp [two, PMF.map_apply, tsum_fintype]
  | some b =>
    cases b <;> norm_num [two, PMF.map_apply, tsum_fintype, Fintype.sum_bool,
      PMF.uniformFintype_apply, ENNReal.toReal_inv]

example :
    let bprob (r : ℝ) (n : ℕ) :=
      (Measure.pi (fun _ : Fin n => two.toMeasure)).real
        {w : Fin n → Option Bool |
          (∑ a : Option Bool, Real.negMulLog
            ((((Finset.univ.filter (fun i : Fin n => w i = a)).card : ℝ) / (n : ℝ)))) ≤ r}
    Tendsto (bprob (Real.log 2 / 2)) atTop (𝓝 0) ∧
      Tendsto (bprob ((Real.log 2 + Real.log 3) / 2)) atTop (𝓝 1) := by
  have hH : (∑ a : Option Bool, Real.negMulLog (two.toMeasure.real {a})) =
      Real.log 2 := by
    simp [Fintype.sum_option, masses, Real.negMulLog_def, Real.log_inv]
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  constructor
  · apply (empirical_entropy_ball_threshold two.toMeasure (Real.log 2 / 2)).2
    rw [hH]
    linarith
  · apply (empirical_entropy_ball_threshold two.toMeasure ((Real.log 2 + Real.log 3) / 2)).1
    rw [hH]
    linarith

end EmpiricalEntropyBallTest
