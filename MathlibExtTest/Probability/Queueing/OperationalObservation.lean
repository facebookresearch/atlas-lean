/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Queueing.OperationalObservation
import Mathlib.Tactic.NormNum

/-! # Exact regressions for finite-window operational observations -/

namespace Queueing

private def sample : OperationalObservation Bool where
  duration := 12
  duration_pos := by norm_num
  arrivals := 11
  systemCompletions := 4
  resourceCompletions k := if k then 6 else 4
  busyTime k := if k then 8 else 2
  busyTime_nonneg k := by cases k <;> norm_num
  busyTime_le_duration k := by cases k <;> norm_num
  systemArea := 42
  systemArea_nonneg := by norm_num

example :
    sample.arrivalRate = 11 / 12 ∧ sample.throughput = 1 / 3 ∧
      sample.utilization true = 2 / 3 ∧ sample.averageNumberInSystem = 7 / 2 := by
  norm_num [sample, OperationalObservation.arrivalRate, OperationalObservation.throughput,
    OperationalObservation.utilization, OperationalObservation.averageNumberInSystem]

-- The first resource has six completions, not the four at the system boundary.
example :
    sample.servicePerVisit true = some (4 / 3) ∧ sample.visitCount true = some (3 / 2) ∧
      sample.serviceDemand true = some 2 ∧ sample.residencePerCompletion = some (21 / 2) := by
  norm_num [sample, OperationalObservation.servicePerVisit, OperationalObservation.visitCount,
    OperationalObservation.serviceDemand, OperationalObservation.residencePerCompletion]

-- For a resource with the same completion count as the system, `B_k/C_k` is `B_k/C`.
example : sample.servicePerVisit false = some (1 / 2) ∧ sample.visitCount false = some 1 := by
  norm_num [sample, OperationalObservation.servicePerVisit, OperationalObservation.visitCount]

example :
    sample.serviceDemand true =
      (sample.visitCount true).bind (fun v => (sample.servicePerVisit true).map (fun s => v * s)) :=
  sample.serviceDemand_eq_visitCount_mul_servicePerVisit true (by norm_num [sample])
    (by norm_num [sample])

private def noSystemCompletions : OperationalObservation Bool :=
  { sample with systemCompletions := 0 }

-- An interval can have resource completions and nonzero area but no system completions.
example :
    noSystemCompletions.throughput = 0 ∧ noSystemCompletions.averageNumberInSystem = 7 / 2 ∧
      noSystemCompletions.servicePerVisit true = some (4 / 3) ∧
      noSystemCompletions.visitCount true = none ∧ noSystemCompletions.serviceDemand true = none ∧
      noSystemCompletions.residencePerCompletion = none := by
  norm_num [noSystemCompletions, sample, OperationalObservation.throughput,
    OperationalObservation.averageNumberInSystem, OperationalObservation.servicePerVisit,
    OperationalObservation.visitCount, OperationalObservation.serviceDemand,
    OperationalObservation.residencePerCompletion]

private def noFirstResourceCompletions : OperationalObservation Bool :=
  { sample with resourceCompletions := fun k => if k then 0 else 4 }

-- Positive busy time without any completions at that resource still contributes to demand.
example :
    noFirstResourceCompletions.utilization true = 2 / 3 ∧
      noFirstResourceCompletions.servicePerVisit true = none ∧
      noFirstResourceCompletions.visitCount true = some 0 ∧
      noFirstResourceCompletions.serviceDemand true = some 2 := by
  norm_num [noFirstResourceCompletions, sample, OperationalObservation.utilization,
    OperationalObservation.servicePerVisit, OperationalObservation.visitCount,
    OperationalObservation.serviceDemand]

-- The data and rates work for any positive real duration, without a stochastic model.
example (t : ℝ) (ht : 0 < t) :
    ∃ o : OperationalObservation Unit, o.duration = t ∧ o.arrivalRate * t = 1 ∧
      o.throughput = 0 := by
  let o : OperationalObservation Unit :=
    { duration := t
      duration_pos := ht
      arrivals := 1
      systemCompletions := 0
      resourceCompletions := fun _ => 0
      busyTime := fun _ => 0
      busyTime_nonneg := fun _ => le_rfl
      busyTime_le_duration := fun _ => ht.le
      systemArea := 0
      systemArea_nonneg := le_rfl }
  refine ⟨o, rfl, ?_, ?_⟩
  · simpa only [o, OperationalObservation.arrivalRate, Nat.cast_one] using
      (div_mul_cancel₀ (1 : ℝ) ht.ne')
  · simp [o, OperationalObservation.throughput]

end Queueing
