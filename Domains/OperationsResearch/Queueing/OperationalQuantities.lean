/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp

/-! # Operational quantities of a queue observation interval

System and resource completion counts have different roles in the ratios measured over
one interval. These definitions use only observed data, not a stochastic queue model.
-/

@[expose] public section

namespace OperationsResearch.Queueing

/-- **Operational quantities of an observation interval.** A positive duration, natural
arrival and completion counts, nonnegative accumulated residence time, and each resource's
completion count and busy time. The resource index can be any type; a system with `k`
resources may use `Fin k`. See Lazowska et al., *Quantitative System Performance*, §§3.2–3.4. -/
structure ObservationInterval (ι : Type*) where
  /-- Duration of the observation interval. -/
  duration : ℝ
  /-- Time-normalized rates require a strictly positive duration. -/
  duration_pos : 0 < duration
  /-- Number of arrivals at the system. -/
  arrivals : ℕ
  /-- Number of completions at the system. -/
  completions : ℕ
  /-- Accumulated time in the system, i.e. the area under its occupancy over the interval. -/
  accumulatedTime : ℝ
  /-- Accumulated time is nonnegative. -/
  accumulatedTime_nonneg : 0 ≤ accumulatedTime
  /-- Number of completions at each resource. -/
  resourceCompletions : ι → ℕ
  /-- Busy time accumulated by each single resource. -/
  busyTime : ι → ℝ
  /-- A resource is busy for between zero and the whole observation duration. -/
  busyTime_mem_Icc : ∀ i, busyTime i ∈ Set.Icc 0 duration

namespace ObservationInterval

variable {ι : Type*}

/-- Observed system arrival rate: the arrival count divided by the duration. -/
noncomputable def arrivalRate (o : ObservationInterval ι) : ℝ := o.arrivals / o.duration

/-- Observed system throughput: the system completion count divided by the duration. -/
noncomputable def throughput (o : ObservationInterval ι) : ℝ := o.completions / o.duration

/-- Observed resource throughput: its completion count divided by the duration. -/
noncomputable def resourceThroughput (o : ObservationInterval ι) (i : ι) : ℝ :=
  o.resourceCompletions i / o.duration

/-- Observed utilization: the resource's busy time divided by the duration. -/
noncomputable def utilization (o : ObservationInterval ι) (i : ι) : ℝ :=
  o.busyTime i / o.duration

/-- Average service requirement per resource completion: the resource's busy time divided by
its completion count, or `none` when that count is zero. -/
noncomputable def serviceRequirement (o : ObservationInterval ι) (i : ι) : Option ℝ :=
  if o.resourceCompletions i = 0 then none else some (o.busyTime i / o.resourceCompletions i)

/-- Visit count: resource completions per system completion, or `none` when no system
completion was observed. -/
noncomputable def visitCount (o : ObservationInterval ι) (i : ι) : Option ℝ :=
  if o.completions = 0 then none else some ((o.resourceCompletions i : ℝ) / o.completions)

/-- Service demand: the resource's busy time per system completion, or `none` when no system
completion was observed. This ratio does not require a resource completion. -/
noncomputable def serviceDemand (o : ObservationInterval ι) (i : ι) : Option ℝ :=
  if o.completions = 0 then none else some (o.busyTime i / o.completions)

/-- Observed average occupancy: the accumulated time in the system divided by the duration. -/
noncomputable def averageOccupancy (o : ObservationInterval ι) : ℝ :=
  o.accumulatedTime / o.duration

/-- Operational average residence time: accumulated time per system completion, or `none`
when no system completion was observed. With boundary jobs this ratio need not equal the
mean of the full sojourn times of the jobs that completed in the interval. -/
noncomputable def residenceTime (o : ObservationInterval ι) : Option ℝ :=
  if o.completions = 0 then none else some (o.accumulatedTime / o.completions)

/-- If both completion counts are positive, service demand is the visit count times the
service requirement. The direct busy-time-per-system-completion ratio is still defined
when the resource completion count is zero and the system completion count is positive. -/
theorem serviceDemand_eq_visitCount_mul_serviceRequirement (o : ObservationInterval ι) (i : ι)
    (hC : o.completions ≠ 0) (hCi : o.resourceCompletions i ≠ 0) :
    o.serviceDemand i = (o.visitCount i).bind fun v => (o.serviceRequirement i).map (v * ·) := by
  simp only [serviceDemand, visitCount, serviceRequirement, hC, hCi, ite_false,
    Option.bind_some, Option.map_some, Option.some.injEq]
  have hi : (o.resourceCompletions i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hCi
  field_simp [hi]

end ObservationInterval

end OperationsResearch.Queueing
