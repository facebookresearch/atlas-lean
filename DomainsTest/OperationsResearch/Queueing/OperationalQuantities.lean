/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.OperationsResearch.Queueing.OperationalQuantities
import Mathlib.Tactic.NormNum

open OperationsResearch.Queueing

namespace DomainsTest.OperationsResearch.Queueing.OperationalQuantities

private noncomputable def observed : ObservationInterval Bool where
  duration := 10
  duration_pos := by norm_num
  arrivals := 20
  completions := 10
  accumulatedTime := 30
  accumulatedTime_nonneg := by norm_num
  resourceCompletions i := if i then 20 else 0
  busyTime i := if i then 4 else 5
  busyTime_mem_Icc i := by cases i <;> norm_num [Set.mem_Icc]

example : observed.arrivalRate = 2 ∧ observed.throughput = 1 ∧
    observed.averageOccupancy = 3 ∧ observed.residenceTime = some 3 := by
  norm_num [observed, ObservationInterval.arrivalRate, ObservationInterval.throughput,
    ObservationInterval.averageOccupancy, ObservationInterval.residenceTime]

-- Using resource rather than system completions in service demand would give 1/5, not 2/5.
example : observed.resourceThroughput true = 2 ∧ observed.utilization true = 2 / 5 ∧
    observed.serviceRequirement true = some (1 / 5) ∧ observed.visitCount true = some 2 ∧
    observed.serviceDemand true = some (2 / 5) := by
  norm_num [observed, ObservationInterval.resourceThroughput, ObservationInterval.utilization,
    ObservationInterval.serviceRequirement, ObservationInterval.visitCount,
    ObservationInterval.serviceDemand]

example : observed.serviceDemand true =
    (observed.visitCount true).bind fun v => (observed.serviceRequirement true).map (v * ·) :=
  observed.serviceDemand_eq_visitCount_mul_serviceRequirement true (by decide) (by decide)

-- Busy work can cross the observation boundary without completing at this resource.
example : observed.serviceRequirement false = none ∧ observed.visitCount false = some 0 ∧
    observed.serviceDemand false = some (1 / 2) := by
  norm_num [observed, ObservationInterval.serviceRequirement, ObservationInterval.visitCount,
    ObservationInterval.serviceDemand]

-- No system completions make the system-denominator ratios undefined, not zero.
example :
    let o := { observed with completions := 0 }
    o.throughput = 0 ∧ o.residenceTime = none ∧ o.visitCount true = none ∧
      o.serviceDemand true = none ∧ o.serviceRequirement true = some (1 / 5) := by
  norm_num [observed, ObservationInterval.throughput, ObservationInterval.residenceTime,
    ObservationInterval.visitCount, ObservationInterval.serviceDemand,
    ObservationInterval.serviceRequirement]

end DomainsTest.OperationsResearch.Queueing.OperationalQuantities
