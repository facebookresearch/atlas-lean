/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic

/-!
# Operational quantities of an observation interval

An observation records elapsed time, event counts, resource busy times, and accumulated time
in the system. These are finite-window data; no stochastic model or steady-state assumption is
needed. Ratios per unit time are defined throughout, while ratios per completion are absent when
the relevant completion count is zero.

## References

* E. D. Lazowska, J. Zahorjan, G. S. Graham, and K. C. Sevcik,
  *Quantitative System Performance: Computer System Analysis Using Queueing Network Models*
  (1984), Chapter 3, §§3.2–3.4, printed pp. 40–43, 47–49.
-/

@[expose] public section

noncomputable section

namespace Queueing

/-- Data recorded over one interval of positive duration. `Resource` indexes the observed
resources (for example, `Fin K` for `K` resources). System completions and resource completions
are counted separately. Busy time is time spent busy within the interval, and `systemArea` is
the integral of the number in the system over the interval, supplied as a recorded total. -/
structure OperationalObservation (Resource : Type*) where
  /-- Elapsed time of the observation interval. -/
  duration : ℝ
  /-- The observation interval has strictly positive duration. -/
  duration_pos : 0 < duration
  /-- Number of arrivals to the system in the interval. -/
  arrivals : ℕ
  /-- Number of completions at the system boundary in the interval. -/
  systemCompletions : ℕ
  /-- Number of service completions at each resource in the interval. -/
  resourceCompletions : Resource → ℕ
  /-- Time each resource spent busy in the interval, including service crossing an endpoint. -/
  busyTime : Resource → ℝ
  /-- Recorded resource busy time is nonnegative. -/
  busyTime_nonneg : ∀ k, 0 ≤ busyTime k
  /-- Each resource can be busy for at most the elapsed time. -/
  busyTime_le_duration : ∀ k, busyTime k ≤ duration
  /-- Accumulated time in the system, including time spent in the interval by requests that
  arrived before it or leave after it. -/
  systemArea : ℝ
  /-- Accumulated time in the system is nonnegative. -/
  systemArea_nonneg : 0 ≤ systemArea

namespace OperationalObservation

variable {Resource : Type*} (o : OperationalObservation Resource)

/-- Arrival rate `A/T`: system arrivals per unit elapsed time. -/
def arrivalRate : ℝ := (o.arrivals : ℝ) / o.duration

/-- System throughput `C/T`: system completions per unit elapsed time. -/
def throughput : ℝ := (o.systemCompletions : ℝ) / o.duration

/-- Utilization `B_k/T`: the fraction of the interval that resource `k` was busy. -/
def utilization (k : Resource) : ℝ := o.busyTime k / o.duration

/-- Average number in the system `W/T`: the accumulated time in the system divided by the
elapsed time. -/
def averageNumberInSystem : ℝ := o.systemArea / o.duration

/-- In-window busy time per observed resource completion `B_k/C_k`, or `none` if resource `k`
had no completions. Service can cross a window endpoint, so this need not be the mean full
service requirement of completed visits. If resource and system completions coincide, this is
`B_k/C`. -/
def servicePerVisit (k : Resource) : Option ℝ :=
  if 0 < o.resourceCompletions k then some (o.busyTime k / (o.resourceCompletions k : ℝ)) else none

/-- Visit count `C_k/C`: observed resource completions per observed system completion, or `none`
if the system had no completions. -/
def visitCount (k : Resource) : Option ℝ :=
  if 0 < o.systemCompletions then some ((o.resourceCompletions k : ℝ) / o.systemCompletions)
  else none

/-- Service demand `B_k/C`: resource busy time per observed system completion, or `none` if the
system had no completions. This ratio can exist even if the resource had no completions. -/
def serviceDemand (k : Resource) : Option ℝ :=
  if 0 < o.systemCompletions then some (o.busyTime k / (o.systemCompletions : ℝ)) else none

/-- Operational residence time `W/C`, or `none` if the system had no completions. This is the
observed area per completion, not necessarily the mean end-to-end sojourn time of the completed
requests, since the interval can cut across their sojourns or include time of other requests. -/
def residencePerCompletion : Option ℝ :=
  if 0 < o.systemCompletions then some (o.systemArea / (o.systemCompletions : ℝ)) else none

/-- When both counts are positive, service demand is visit count times in-window busy time per
observed resource completion: `D_k = V_k * S_k`. -/
theorem serviceDemand_eq_visitCount_mul_servicePerVisit (k : Resource)
    (hSystem : 0 < o.systemCompletions) (hResource : 0 < o.resourceCompletions k) :
    o.serviceDemand k =
      (o.visitCount k).bind (fun v => (o.servicePerVisit k).map (fun s => v * s)) := by
  have hk : (o.resourceCompletions k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hResource)
  have h : (o.resourceCompletions k : ℝ) / o.systemCompletions *
      (o.busyTime k / o.resourceCompletions k) = o.busyTime k / o.systemCompletions := by
    calc
      _ = ((o.resourceCompletions k : ℝ) * (o.resourceCompletions k : ℝ)⁻¹) *
          (o.busyTime k * (o.systemCompletions : ℝ)⁻¹) := by
        simp only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
      _ = _ := by rw [mul_inv_cancel₀ hk, one_mul, div_eq_mul_inv]
  simpa [serviceDemand, visitCount, servicePerVisit, hSystem, hResource] using congrArg some h.symm

end OperationalObservation

end Queueing
