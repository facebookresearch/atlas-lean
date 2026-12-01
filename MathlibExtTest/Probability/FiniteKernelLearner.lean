/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FiniteKernelLearner

/-! Regression tests for finite-horizon stopping, exact labels and the joint output tag. -/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace MathlibExt.Probability.FiniteKernelLearner

private noncomputable def scripted (s : UnitSphere 1) (start : Action 1)
    (next : Fin 2 → State 1 → Observation 1 → Action 1) : FiniteKernelLearner 1 1 2 where
  initial := PMF.pure start
  transition i q obs := PMF.pure (next i q obs)
  output _ := Measure.dirac s
  output_probability _ := by infer_instance

-- Neither row can change an initial stop, even though either would select a different state.
private noncomputable def stopAtStart (s : UnitSphere 1) : FiniteKernelLearner 1 1 2 :=
  scripted s (true, 1) (fun _ _ _ ↦ (true, 0))

example (s : UnitSphere 1) (obs : Fin 2 → Observation 1) :
    (stopAtStart s).run obs 2 = PMF.pure (.inr (0, 1)) := by
  let K := stopAtStart s
  have h0 : K.run obs 0 = PMF.pure (.inr (0, 1)) := by
    simp only [run_zero, K, stopAtStart, scripted, PMF.pure_bind, destination_stop]
  change K.run obs 2 = _
  rw [K.run_succ obs 1 (by decide), K.run_succ obs 0 (by decide), h0]
  simp only [PMF.pure_bind, step_stopped]

-- The first observation stops at state 1. A second transition would stop at state 0 instead.
private noncomputable def stopAfterFirst (s : UnitSphere 1) : FiniteKernelLearner 1 1 2 :=
  scripted s (false, 0) (fun i _ _ ↦ if i = 0 then (true, 1) else (true, 0))

example (s : UnitSphere 1) (obs : Fin 2 → Observation 1) :
    (stopAfterFirst s).run obs 2 = PMF.pure (.inr (1, 1)) := by
  let K := stopAfterFirst s
  have h0 : K.run obs 0 = PMF.pure (.inl 0) := by
    simp only [run_zero, K, stopAfterFirst, scripted, PMF.pure_bind, destination_continue]
  have h1 : K.run obs 1 = PMF.pure (.inr (1, 1)) := by
    rw [K.run_succ obs 0 (by decide), h0, PMF.pure_bind, step_active]
    change (K.transition 0 0 (obs 0)).bind _ = _
    simp [K, stopAfterFirst, scripted]
  change K.run obs 2 = _
  rw [K.run_succ obs 1 (by decide), h1]
  simp only [PMF.pure_bind, step_stopped]

private noncomputable def clockRows (s : UnitSphere 1) : Rows 1 2 :=
  fun i ↦ if i = 0 then 0 else s.val

-- Only the intended labelled row at each index, with the correct previous state, continues.
private noncomputable def chronological (s : UnitSphere 1) : FiniteKernelLearner 1 1 2 := by
  classical
  exact scripted s (false, 0) fun i q obs ↦
    if i = 0 then
      if q = 0 ∧ obs = (0, 0) then (false, 1) else (true, 0)
    else if q = 1 ∧ obs = (s.val, 1) then (false, 1) else (true, 0)

private theorem chronological_run (s : UnitSphere 1) :
    (chronological s).run (labelledRows s (clockRows s)) 2 = PMF.pure (.inl 1) := by
  let K := chronological s
  let obs := labelledRows s (clockRows s)
  have hi : (1 : Fin 2) ≠ 0 := by decide
  have hObs0 : obs 0 = (0, 0) := by simp [obs, clockRows]
  have hObs1 : obs 1 = (s.val, 1) := by
    have hn : ‖s.val‖ = 1 := mem_sphere_zero_iff_norm.mp s.property
    simp [obs, clockRows, hi, hn]
  have hNext0 : K.transition 0 0 (obs 0) = PMF.pure (false, 1) := by
    rw [hObs0]
    simp [K, chronological, scripted]
  have hNext1 : K.transition 1 1 (obs 1) = PMF.pure (false, 1) := by
    rw [hObs1]
    simp [K, chronological, scripted, hi]
  have h0 : K.run obs 0 = PMF.pure (.inl 0) := by
    simp only [run_zero, K, chronological, scripted, PMF.pure_bind, destination_continue]
  have h1 : K.run obs 1 = PMF.pure (.inl 1) := by
    rw [K.run_succ obs 0 (by decide), h0, PMF.pure_bind, step_active]
    change (K.transition 0 0 (obs 0)).bind _ = _
    simp only [hNext0, PMF.pure_bind, destination_continue]
  change K.run obs 2 = _
  rw [K.run_succ obs 1 (by decide), h1, PMF.pure_bind, step_active]
  change (K.transition 1 1 (obs 1)).bind _ = _
  simp only [hNext1, PMF.pure_bind, destination_continue]

private theorem horizonTag : terminalTag (.inl 1 : RunState 1 2) = (2, 1) :=
  terminalTag_active 1

-- At the horizon the still-active state is retained in the tag, and the output is the signal.
example (s : UnitSphere 1) :
    (chronological s).conditionalSuccess (angularError s s) s (clockRows s) {(2, 1)} = 1 := by
  rw [conditionalSuccess_eq, jointLaw_apply_of_run_eq_pure _ _ (chronological_run s)
    (measurableSet_successEvent _ _ _), horizonTag]
  change Measure.dirac s _ = 1
  apply Measure.dirac_apply_of_mem
  simp

-- The same run has no success mass at the earlier time, even allowing every state there.
example (s : UnitSphere 1) :
    (chronological s).conditionalSuccess (angularError s s) s (clockRows s) {p | p.1 = 1} = 0 := by
  rw [conditionalSuccess_eq, jointLaw_apply_of_run_eq_pure _ _ (chronological_run s)
    (measurableSet_successEvent _ _ _), horizonTag]
  suffices h : (fun y : UnitSphere 1 ↦ (((2, 1) : Tag 1 2), y)) ⁻¹'
      successEvent (angularError s s) s {p | p.1 = 1} = ∅ by rw [h, measure_empty]
  apply Set.ext
  intro y
  simp [show (2 : Fin 3) ≠ 1 by decide]

end MathlibExt.Probability.FiniteKernelLearner
