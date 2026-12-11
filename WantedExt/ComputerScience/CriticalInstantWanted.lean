/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Scheduling.RealTime.PeriodicTasks
public import Mathlib.Data.Fin.VecNotation

/-! # The critical instant theorem for fixed-priority periodic tasks -/

namespace Cslib.Scheduling.RealTime

/-- Fix the run-times and periods of a finite set of periodic tasks and a fixed priority rule.
Only periodic tasks run. Time is in slots, phases are arbitrary natural-number release offsets,
and the priority-driven schedule breaks equal priorities by the task index (smaller comes first).
Each request's deadline is its task's next release; an unfinished request is dropped then.

If the rule is feasible for every phase vector, then any request for task $i$ released together
with a request for every task preceding $i$ has a response time that is largest among all
requests for $i$ over all phase vectors. Precedence compares the fixed priorities first, then
indices. A missed deadline has no response time in this slot model.

Separately, if every first request in the all-zero phase vector is fulfilled by its deadline,
then the same rule is feasible for every phase vector. This implication does not assume
feasibility in advance.

Sources: C. L. Liu and J. W. Layland, *Scheduling algorithms for multiprogramming in a
hard-real-time environment*, J. ACM 20(1) (1973), 46–61, §4, Theorem 1 and the following remark;
R. Bettati, *Priority Driven Scheduling*, CPSC 663 lecture slides (2016), p. 12, for the
completion hypothesis in the response-time claim. The source does not prove this formulation
for a discrete scheduler that drops jobs at their deadlines. -/
public theorem_wanted critical_instant_theorem {ι π : Type*} [Fintype ι] [LinearOrder ι]
    [LinearOrder π] (tasks : TaskSet ι) (rule : PriorityRule ι π)
    (hfixed : IsFixedPriority ι π rule) :
    let phased : (ι → ℕ) → TaskSet ι := fun φ i ↦ { tasks i with phase := φ i }
    let sched := fun φ ↦ produceSchedule (phased φ) rule
    let zeroPhases : ι → ℕ := fun _ ↦ 0
    ((∀ φ, Feasible (phased φ) (sched φ)) →
      ∀ φ i k,
        (∀ j, (rule j 0 < rule i 0 ∨ (rule j 0 = rule i 0 ∧ j < i)) →
          ∃ l, release (phased φ) j l = release (phased φ) i k) →
        ∃ r, responseTime (phased φ) (sched φ) i k = some r ∧
          ∀ ψ l r', responseTime (phased ψ) (sched ψ) i l = some r' → r' ≤ r) ∧
    ((∀ i, ¬ RequestOverflow (phased zeroPhases) (sched zeroPhases) i 0) →
      ∀ φ, Feasible (phased φ) (sched φ))

/-- Two examples distinguishing feasibility for every phase vector from feasibility at a
single phase vector. Priorities are fixed in the listed order, highest first, and a task triple
is (run-time, period, phase).

1. For $(2,5,0),(1,2,0),(1,5,0)$ the second task's first request overflows, and the third task's
   requests at times $0$ and $5$ have response times $4$ and $5$, respectively.
2. For $(3,6,0),(1,3,1),(1,6,5)$ the schedule is feasible. Keeping the run-times and periods
   and varying all three phases, whenever a request of the first task is released together
   with a request of the second task, that second-task request overflows.

Liu and Layland do not prove these two examples; they are calculations in the dropping
slot model rather than examples from the continuous-time source. -/
public theorem_wanted critical_instant_feasibility_examples :
    let rule : PriorityRule (Fin 3) (Fin 3) := fun i _ ↦ i
    let A : TaskSet (Fin 3) :=
      ![⟨2, 5, 0, by decide, by decide⟩, ⟨1, 2, 0, by decide, by decide⟩,
        ⟨1, 5, 0, by decide, by decide⟩]
    let B : (Fin 3 → ℕ) → TaskSet (Fin 3) := fun φ ↦
      ![⟨3, 6, φ 0, by decide, by decide⟩, ⟨1, 3, φ 1, by decide, by decide⟩,
        ⟨1, 6, φ 2, by decide, by decide⟩]
    let B₀ := B ![0, 1, 5]
    RequestOverflow A (produceSchedule A rule) 1 0 ∧
      responseTime A (produceSchedule A rule) 2 0 = some 4 ∧
      responseTime A (produceSchedule A rule) 2 1 = some 5 ∧
      Feasible B₀ (produceSchedule B₀ rule) ∧
      ∀ φ k l, release (B φ) 0 k = release (B φ) 1 l →
        RequestOverflow (B φ) (produceSchedule (B φ) rule) 1 l

end Cslib.Scheduling.RealTime
