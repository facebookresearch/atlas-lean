/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.ScalarRelaxation

/-! A ramp input distinguishes the time-dependent forcing from its initial value. -/

open MathlibExt.Biology.Dynamics.FeedForwardLoop

example : relaxation 2 (fun s ↦ s) 3 0 = 3 := by simp [relaxation]

/-- With no damping the derivative follows the current input, independently of the initial state. -/
example (t : ℝ) : HasDerivAt (relaxation 0 (fun s ↦ s) 3) t t := by
  simpa using hasDerivAt_relaxation (α := 0) (P := fun s ↦ s) 3
    continuous_id.intervalIntegrable continuous_id.continuousAt

/-- With no forcing the relaxation decays exponentially from its initial value. -/
example (t : ℝ) : relaxation 2 (fun _ ↦ 0) 3 t = Real.exp (-2 * t) * 3 := by
  rw [relaxation_eq_exp_mul]
  simp

/-- A forcing term switched on at time `1`, so not continuous there. -/
private noncomputable def switchOn : ℝ → ℝ := (Set.Ioi (1 : ℝ)).indicator fun _ ↦ 1

private theorem intervalIntegrable_switchOn (a b : ℝ) :
    IntervalIntegrable switchOn MeasureTheory.volume a b :=
  (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
    (measurable_const.indicator measurableSet_Ioi).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ by
      unfold switchOn
      by_cases ht : t ∈ Set.Ioi (1 : ℝ) <;> simp [ht])

/-- Under the discontinuous forcing `switchOn`, the relaxation is still continuous. -/
example : Continuous (relaxation 2 switchOn 3) :=
  continuous_relaxation 3 intervalIntegrable_switchOn

/-- Under the discontinuous forcing `switchOn`, the relaxation solves `z' = P - 2 z` in integral
form, across the switching time. -/
example : relaxation 2 switchOn 3 5 =
    3 + ∫ s in (0 : ℝ)..5, (switchOn s - 2 * relaxation 2 switchOn 3 s) :=
  relaxation_eq_add_integral 3 (by norm_num) (intervalIntegrable_switchOn 0 5)
