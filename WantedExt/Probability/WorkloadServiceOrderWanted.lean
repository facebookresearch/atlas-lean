/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace WantedExt.Probability.WorkloadServiceOrder

/-- The total remaining service requirement at time `t`. -/
public noncomputable def workload {ι : Type*} (r : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' i, r i t

private noncomputable def arrivalWork {ι : Type*} (a b : ι → ℝ) (s t : ℝ) : ℝ :=
  ∑' i, if s < a i ∧ a i ≤ t then b i else 0

/-- Remaining requirements are nonnegative, bounded by the original requirements, zero before
arrival, and nonincreasing after arrival. Aggregate conservation subtracts exactly the time
spent busy, expressing unit service speed and absence of idling, creation, or loss of work. -/
private def IsWorkConserving {ι : Type*} (a b : ι → ℝ) (r : ι → ℝ → ℝ) : Prop :=
  (∀ i t, 0 ≤ r i t ∧ r i t ≤ b i ∧ (t < a i → r i t = 0)) ∧
  (∀ i s t, a i ≤ s → s ≤ t → r i t ≤ r i s) ∧
  Measurable (workload r) ∧
  ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    workload r t = workload r s + arrivalWork a b s t -
      ∫ u in s..t, (if 0 < workload r u then (1 : ℝ) else 0)

private def busyTimes {ι : Type*} (r : ι → ℝ → ℝ) : Set ℝ :=
  {t | 0 ≤ t ∧ 0 < workload r t}

/-- The workload of a single-server queue is independent of its work-conserving service order,
including preemptive orders. Customers have countable indices, finite nonnegative service
requirements, and finitely many arrivals up to each nonnegative time; customers already present
at time zero are included in this finite set. Time-zero workloads are compared after any arrivals
at zero and must agree. Workload paths are measurable and satisfy aggregate conservation with
unit-speed service whenever positive.

For every sample path, the two workloads agree for all nonnegative times. At each positive time
the jump is the sum of requirements of customers arriving then, including simultaneous arrivals.
On an arrival-free interval the workload is its initial value minus elapsed time, clipped at zero.
Busy periods are the connected components of the set of nonnegative times with positive workload.
For random arrival data and remaining requirements on a probability space, if the first workload
has a time-independent marginal law, every discipline has the same time-independent extended
nonnegative mean. No finite-mean assumption is needed. Deterministic queues are the instance of a
one-point probability space.

Adan and Resing, *Queueing Systems* (26 March 2015), §9.4, after (9.8), give the workload
observation for a stable single-server queue with nonpreemptive service and selection independent
of service times. Here the aggregate balance also permits preemption without lost work.
https://www.win.tue.nl/~iadan/queueing.pdf. -/
public theorem_wanted workloadIndependentOfServiceOrder
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a b : Ω → ι → ℝ) (R : Fin 2 → Ω → ι → ℝ → ℝ)
    (harrivals : ∀ ω t, 0 ≤ t → Set.Finite {i | a ω i ≤ t})
    (hservice : ∀ ω i, 0 ≤ b ω i)
    (hwork : ∀ k ω, IsWorkConserving (a ω) (b ω) (R k ω))
    (hinitial : ∀ ω, workload (R 0 ω) 0 = workload (R 1 ω) 0) :
    (∀ ω,
      (∀ t : ℝ, 0 ≤ t → workload (R 0 ω) t = workload (R 1 ω) t) ∧
      (∀ (k : Fin 2) (t : ℝ), 0 < t →
        Tendsto (workload (R k ω)) (𝓝[<] t)
          (𝓝 (workload (R k ω) t - ∑' i, if a ω i = t then b ω i else 0))) ∧
      (∀ (k : Fin 2) (s t : ℝ), 0 ≤ s → s ≤ t →
        (∀ i, a ω i ∉ Set.Ioc s t) →
        workload (R k ω) t = max 0 (workload (R k ω) s - (t - s))) ∧
      (∀ t : ℝ, connectedComponentIn (busyTimes (R 0 ω)) t =
        connectedComponentIn (busyTimes (R 1 ω)) t)) ∧
    ((∀ t : ℝ, 0 ≤ t →
        IdentDistrib (fun ω => workload (R 0 ω) t)
          (fun ω => workload (R 0 ω) 0) μ μ) →
      ∀ (k : Fin 2) (t : ℝ), 0 ≤ t →
        (∫⁻ ω, ENNReal.ofReal (workload (R k ω) t) ∂μ) =
          ∫⁻ ω, ENNReal.ofReal (workload (R 0 ω) 0) ∂μ)

end WantedExt.Probability.WorkloadServiceOrder
