/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.OperationsResearch.Queueing.OperationalQuantities
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Operational quantities of an observation interval -/

open MeasureTheory OperationsResearch.Queueing

namespace WantedExt.Probability

/-- **Operational quantities of an observation interval.** For a positive observation
duration, arrival rate and throughput are arrivals and system completions per unit time.
Each resource's utilization is busy time per unit time, and its service requirement is
busy time per resource completion. Visit count is resource completions per system completion;
service demand is busy time per system completion and, when both completion counts are
positive, equals visit count times service requirement. Average occupancy is accumulated
time divided by duration, and operational average residence time is accumulated time per
system completion.

The finite resource set is `Fin K`. The observation data include nonnegative accumulated
time and busy times between zero and the duration. Completion-normalized quantities are
`Option ℝ`, with `none` for a zero denominator. For a single resource whose completions
are the system completions, the service requirement is busy time per system completion.

The nondecreasing cumulative counting functions `a` and `c` are aligned so that `a - c`
is the number present, including requests already present at the start. Their increments
over `(0, duration]` give the observed counts. The measurement hypothesis `hW` identifies
accumulated time with the area between these counting functions; it is supplied observation
data. Requests crossing either endpoint contribute only their time inside the interval, so
operational residence time need not be the mean full sojourn time of completed requests.

Source: E. D. Lazowska, J. Zahorjan, G. S. Graham and K. C. Sevcik,
*Quantitative System Performance: Computer System Analysis Using Queueing Network Models*,
Prentice-Hall, 1984, Chapter 3, §§3.2–3.4,
https://homes.cs.washington.edu/~lazowska/qsp/. -/
public theorem_wanted operationalQuantities_observationInterval {K : ℕ}
    (o : ObservationInterval (Fin K)) (a c : ℝ → ℕ)
    (ha : MonotoneOn a (Set.Icc 0 o.duration))
    (hc : MonotoneOn c (Set.Icc 0 o.duration))
    (hPresent : ∀ t ∈ Set.Icc 0 o.duration, c t ≤ a t)
    (hArrivals : o.arrivals = a o.duration - a 0)
    (hCompletions : o.completions = c o.duration - c 0)
    (hW : o.accumulatedTime =
      ∫ t in (0 : ℝ)..o.duration, ((a t : ℝ) - (c t : ℝ))) :
    o.arrivalRate = (o.arrivals : ℝ) / o.duration ∧
    o.throughput = (o.completions : ℝ) / o.duration ∧
    (∀ k : Fin K,
      o.utilization k = o.busyTime k / o.duration ∧
      (0 < o.resourceCompletions k →
        o.serviceRequirement k = some (o.busyTime k / (o.resourceCompletions k : ℝ))) ∧
      (o.resourceCompletions k = 0 → o.serviceRequirement k = none) ∧
      (0 < o.completions →
        o.visitCount k = some ((o.resourceCompletions k : ℝ) / (o.completions : ℝ)) ∧
        o.serviceDemand k = some (o.busyTime k / (o.completions : ℝ))) ∧
      (o.completions = 0 → o.visitCount k = none ∧ o.serviceDemand k = none) ∧
      (0 < o.completions → 0 < o.resourceCompletions k →
        o.serviceDemand k =
          (o.visitCount k).bind fun v => (o.serviceRequirement k).map (v * ·)) ∧
      (o.resourceCompletions k = o.completions → 0 < o.completions →
        o.serviceRequirement k = some (o.busyTime k / (o.completions : ℝ)))) ∧
    o.averageOccupancy = o.accumulatedTime / o.duration ∧
    o.averageOccupancy =
      (∫ t in (0 : ℝ)..o.duration, ((a t : ℝ) - (c t : ℝ))) / o.duration ∧
    (0 < o.completions →
      o.residenceTime = some (o.accumulatedTime / (o.completions : ℝ)) ∧
      o.residenceTime = some
        ((∫ t in (0 : ℝ)..o.duration, ((a t : ℝ) - (c t : ℝ))) /
          (o.completions : ℝ))) ∧
    (o.completions = 0 → o.residenceTime = none)

end WantedExt.Probability
