/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Moments.ConditionalLinearCombination
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory

namespace ConditionalLinearCombinationTest

-- Revealing the whole outcome allows a genuinely random weight. A constant factor with second
-- moment four scales its weight's second moment by four; no unconditional independence is used.
example {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : Ω → ℝ) (ha : MemLp a 2 μ) :
    (∫ ω, (a ω * 2) ^ 2 ∂μ) = (∫ ω, a ω ^ 2 ∂μ) * 4 := by
  let Z : Unit → Ω → ℝ := fun _ _ => 2
  have h : HasDiagonalCondMoments μ m Finset.univ Z (fun _ => 4) := by
    refine ⟨le_rfl, fun _ _ => memLp_const 2, ?_⟩
    intro i _ j _
    have hfun : Z i * Z j = fun _ => (4 : ℝ) := by ext; norm_num [Z]
    simp [hfun, condExp_const le_rfl, Subsingleton.elim i j]
  simpa [Z] using h.integral_sq_sum_mul (a := fun _ => a) (fun _ _ => ha.aestronglyMeasurable)
    (fun _ _ => ha.mul_const 2)

-- With one factor, a nonzero conditional mean cannot simply be dropped in a variance formula.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Var[fun _ : Ω => (2 : ℝ); μ] ≠ ∫ _ : Ω, (2 : ℝ) ^ 2 ∂μ := by
  rw [variance_eq_integral measurable_const.aemeasurable]
  norm_num

end ConditionalLinearCombinationTest
