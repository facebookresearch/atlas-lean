/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.StoppedChangeOfMeasure

open Cslib.MachineLearning.Bandit MeasureTheory
open scoped ENNReal

namespace CSLibExtTest.MachineLearning.Bandit.StoppedChangeOfMeasureTests

-- A stop before the first pull charges no arm, even on a path that always selects it.
example {k : ℕ} [NeZero k] (a : Fin k) (ω : Trajectory k) :
    stoppedPullCount (fun _ ↦ 0) a ω = 0 := by
  rw [stoppedPullCount_of_eq (n := 0) rfl, pullCount_eq_sum]; simp

-- Stopping after observing the first reward, or continuing for exactly one more round.
example (ω : Trajectory 1) :
    stoppedPullCount (fun w ↦ if (w 0).2 ≤ 0 then 1 else 2) 0 ω =
      if (ω 0).2 ≤ 0 then 1 else 2 := by
  split_ifs with h
  · rw [stoppedPullCount_of_eq (n := 1) (by simp [h]), pullCount_eq_sum]
    simp [Subsingleton.elim ((ω 0).1) 0, Trajectory.prefix]
  · rw [stoppedPullCount_of_eq (n := 2) (by simp [h]), pullCount_eq_sum]
    simp [Fin.sum_univ_two, Trajectory.prefix, Subsingleton.elim ((ω 0).1) 0,
      Subsingleton.elim ((ω 1).1) 0]

-- The first reward decides whether a second observation is taken. The stopping event itself
-- is measurable at the random horizon, not just at the deterministic cap of two.
example {k : ℕ} [NeZero k] (ν ν' : StochasticBandit k) (π : Policy k) :
    let τ : Trajectory k → WithTop ℕ := fun w ↦ if (w 0).2 ≤ 0 then 1 else 2
    let E := {w | τ w = 1}
    MathlibExt.InformationTheory.binaryRelativeEntropy
      ⟨(trajectoryLaw ν π).real E, by simp⟩ ⟨(trajectoryLaw ν' π).real E, by simp⟩ ≤
      ∑ a, (∫⁻ w, stoppedPullCount τ a w ∂trajectoryLaw ν π) *
        InformationTheory.klDiv (ν.law a) (ν'.law a) := by
  classical
  intro τ E
  let s : Set (Trajectory k) := {w | (w 0).2 ≤ 0}
  have hs : MeasurableSet[observationFiltration k 1] s :=
    ⟨{h : History k 1 | (h 0).2 ≤ 0}, measurableSet_le (measurable_pi_apply 0).snd
      measurable_const, rfl⟩
  have ht : IsStoppingTime (observationFiltration k) τ := by
    have eq : τ = s.piecewise (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) (fun _ ↦ ((2 : ℕ) : WithTop ℕ)) := by
      funext w; by_cases h : (w 0).2 ≤ 0 <;> simp [τ, s, Set.piecewise, h]
    rw [eq]
    exact isStoppingTime_piecewise_const (show 1 ≤ (2 : ℕ) by decide) hs
  apply binaryRelativeEntropy_le_stoppedPullCount_of_bounded ν ν' π ht (n := 2)
  · intro ω; dsimp [τ]; split <;> norm_num
  · exact ht.measurableSet_eq' 1

end CSLibExtTest.MachineLearning.Bandit.StoppedChangeOfMeasureTests
