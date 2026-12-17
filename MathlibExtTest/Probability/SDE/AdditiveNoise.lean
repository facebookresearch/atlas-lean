/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SDE.AdditiveNoise
import Mathlib.Tactic.NormNum

open MeasureTheory Set MetaMathlibExt.Probability.SDE
open scoped NNReal

namespace MathlibExtTest.Probability.SDE.AdditiveNoise

private def zeroDrift (_t : ℝ≥0) (_x : ℝ) : ℝ := 0

private lemma zeroMeas : Measurable (Function.uncurry zeroDrift) := measurable_const

private lemma zeroLip (t : ℝ≥0) : LipschitzWith 0 (zeroDrift t) :=
  LipschitzWith.of_dist_le_mul fun _ _ => by simp [zeroDrift]

private lemma zeroInt (T : ℝ≥0) :
    IntervalIntegrable (fun r : ℝ => zeroDrift r.toNNReal 0) volume 0 T := intervalIntegrable_const

-- With zero drift the noise's initial value is subtracted, not added to the initial position.
example (w : C(ℝ≥0, ℝ)) (u : ℝ≥0) :
    additiveNoiseSolution zeroMeas 0 zeroLip zeroInt 2 7 w u = 7 + (w u - w 0) := by
  rw [additiveNoiseSolution_eq zeroMeas 0 zeroLip zeroInt]
  simp [zeroDrift]

-- No part of the future forcing is needed at horizon zero.
example (w : C(ℝ≥0, ℝ)) (u : ℝ≥0) :
    solutionThrough zeroMeas 0 zeroLip zeroInt 0 0 w u = w 0 := by
  have he : solutionThrough zeroMeas 0 zeroLip zeroInt 0 0 w = truncatePath 0 w := by
    apply solutionThrough_eq_truncate_of_solution
    intro s hs
    simp [zeroDrift]
  rw [he, truncatePath_apply, min_eq_right zero_le]

private noncomputable def stepDrift (t : ℝ≥0) (_x : ℝ) : ℝ := if t ≤ 1 then 2 else 3

private lemma stepMeas : Measurable (Function.uncurry stepDrift) :=
  measurable_const.ite (measurableSet_le measurable_fst measurable_const) measurable_const

private lemma stepLip (t : ℝ≥0) : LipschitzWith 0 (stepDrift t) :=
  LipschitzWith.of_dist_le_mul fun _ _ => by simp [stepDrift]

private lemma stepInt (T : ℝ≥0) :
    IntervalIntegrable (fun r : ℝ => stepDrift r.toNNReal 0) volume 0 T := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le T.2).mpr
  have hm : Measurable (fun r : ℝ => stepDrift r.toNNReal 0) :=
    stepMeas.comp (measurable_real_toNNReal.prodMk (measurable_const (a := (0 : ℝ))))
  refine IntegrableOn.of_bound measure_Icc_lt_top hm.aestronglyMeasurable 3 ?_
  exact ae_of_all _ fun r => by
    unfold stepDrift
    split_ifs <;> norm_num

-- The drift has a jump in absolute time. Starting at time two puts all subsequent ages above it.
example : additiveNoiseSolution stepMeas 0 stepLip stepInt 2 7 (0 : C(ℝ≥0, ℝ)) 1 = 10 := by
  rw [additiveNoiseSolution_eq stepMeas 0 stepLip stepInt]
  have he :
      (∫ r in (0 : ℝ)..((1 : ℝ≥0) : ℝ), stepDrift (2 + r.toNNReal)
        (additiveNoiseSolution stepMeas 0 stepLip stepInt 2 7 (0 : C(ℝ≥0, ℝ)) r.toNNReal)) =
      ∫ _ in (0 : ℝ)..((1 : ℝ≥0) : ℝ), (3 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro r _
    have h : (1 : ℝ≥0) < 2 + r.toNNReal :=
      (by norm_num : (1 : ℝ≥0) < 2).trans_le (le_add_right le_rfl)
    simp [stepDrift, not_le_of_gt h]
  rw [he]
  norm_num [intervalIntegral.integral_const]

end MathlibExtTest.Probability.SDE.AdditiveNoise
