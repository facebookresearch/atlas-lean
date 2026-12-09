/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Scheduling.RealTime.PeriodicTasks
public import CSLibExt.Scheduling.RealTime.MeasurableJobSchedules
public import Mathlib.Basic.ENNReal.Operations

set_option autoImplicit false

@[expose] public noncomputable section

namespace Cslib.Scheduling.RealTime.SporadicTasks

open MeasureTheory Set
open scoped NNReal ENNReal

structure Task where
  C : ℝ≥0
  T : ℝ≥0
  D : ℝ≥0
  hT : 0 < T
  hD : 0 < D

def ImplicitDeadline (τ : Task) : Prop := τ.D = τ.T

def Admissible {n : ℕ} (tasks : Fin n → Task) (jobs : Fin n → ℕ → Job) : Prop :=
  ∀ i k, (jobs i k).release + (tasks i).T ≤ (jobs i (k + 1)).release ∧
    (jobs i k).work ≤ (tasks i).C ∧
    (jobs i k).deadline = (jobs i k).release + (tasks i).D

def Periodic {n : ℕ} (tasks : Fin n → Task) (jobs : Fin n → ℕ → Job) : Prop :=
  Admissible tasks jobs ∧
    ∀ i k, (jobs i (k + 1)).release = (jobs i k).release + (tasks i).T

def ofPeriodicTask (τ : PeriodicTask) : Task where
  C := τ.C
  T := τ.T
  D := τ.T
  hT := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one τ.hT
  hD := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one τ.hT

def periodicJobs {n : ℕ} (tasks : TaskSet (Fin n)) (i : Fin n) (k : ℕ) : Job where
  release := release tasks i k
  work := (tasks i).C
  deadline := deadline tasks i k
  release_le_deadline := by
    exact_mod_cast (show release tasks i k ≤ deadline tasks i k from by
      simp [release, deadline, Nat.succ_mul])

structure Execution {n : ℕ} (jobs : Fin n → ℕ → Job) where
  assign : ℝ → Option (Fin n × ℕ)
  measurable_assign : @NullMeasurable ℝ (Option (Fin n × ℕ)) _ ⊤ assign volume
  released : ∀ t i k, assign t = some (i, k) → ((jobs i k).release : ℝ) ≤ t

def service {n : ℕ} {jobs : Fin n → ℕ → Job} (σ : Execution jobs)
    (i : Fin n) (k : ℕ) (t : ℝ≥0) : ℝ :=
  volume.real (Ico 0 (t : ℝ) ∩ σ.assign ⁻¹' {some (i, k)})

def Active {n : ℕ} {jobs : Fin n → ℕ → Job} (σ : Execution jobs)
    (i : Fin n) (k : ℕ) (t : ℝ≥0) : Prop :=
  (jobs i k).release ≤ t ∧ service σ i k t < (jobs i k).work

def FixedPriority {n : ℕ} {jobs : Fin n → ℕ → Job}
    (rule : PriorityRule (Fin n) ℕ) (σ : Execution jobs) : Prop :=
  IsFixedPriority (Fin n) ℕ rule ∧
    Function.Injective (fun i => rule i 0) ∧
    ∀ t : ℝ≥0,
      (σ.assign t = none ↔ ¬ ∃ i k, Active σ i k t) ∧
      (∀ i k, σ.assign t = some (i, k) →
        Active σ i k t ∧ ∀ j l, Active σ j l t → rule i k ≤ rule j l)

def jobResponseTime {n : ℕ} {jobs : Fin n → ℕ → Job} (σ : Execution jobs)
    (i : Fin n) (k : ℕ) : ℝ≥0∞ :=
  sInf {r | ∃ t : ℝ≥0, (jobs i k).release ≤ t ∧
    (jobs i k).work ≤ service σ i k t ∧
    r = ENNReal.ofReal ((t : ℝ) - (jobs i k).release)}

def worstCaseResponseTime {n : ℕ} (tasks : Fin n → Task)
    (rule : PriorityRule (Fin n) ℕ) (i : Fin n) : ℝ≥0∞ :=
  sSup {r | ∃ jobs : Fin n → ℕ → Job, Admissible tasks jobs ∧
    ∃ σ : Execution jobs, FixedPriority rule σ ∧ ∃ k, r = jobResponseTime σ i k}

def Schedulable {n : ℕ} (tasks : Fin n → Task)
    (rule : PriorityRule (Fin n) ℕ) : Prop :=
  IsFixedPriority (Fin n) ℕ rule ∧ Function.Injective (fun i => rule i 0) ∧
    ∀ i, worstCaseResponseTime tasks rule i ≤ (tasks i).D

def DeadlineMonotonic {n : ℕ} (tasks : Fin n → Task)
    (rule : PriorityRule (Fin n) ℕ) : Prop :=
  IsFixedPriority (Fin n) ℕ rule ∧ Function.Injective (fun i => rule i 0) ∧
    ∀ i j, (tasks i).D < (tasks j).D → rule i 0 < rule j 0

/-- **Constrained-deadline sporadic tasks.** The class consists exactly of triples
`τ = (C, T, D)` with `C ≥ 0`, `T > 0`, `D > 0` and `D ≤ T`.
For a finite family, jobs are indexed by `k : ℕ`, with nonnegative real releases;
`Admissible` means consecutive releases differ by at least `T`, work lies in `[0, C]`,
and the absolute deadline is release plus `D`. Deadlines are requirements, not
assumptions that a schedule meets them. Jobs are independent and ready at release.

`ImplicitDeadline` means `D = T`; `Periodic` means release gaps equal `T`.
`ofPeriodicTask` and `periodicJobs` use the integer parameters, releases and deadlines
of the Liu–Layland model underlying `Cslib.Scheduling.RealTime.Feasible`.

Executions are measurable, preemptible assignments of one unit-speed processor.
`FixedPriority` reuses `IsFixedPriority`, requires distinct task priorities, and runs
an active job of least numerical priority at each time, idling only if none is active.
Jobs remain active after missed deadlines; jobs of one task may tie.
Service is Lebesgue measure of execution before the queried time.
`jobResponseTime` is the first completion time minus release, or infinity if the
required service is never attained; zero-work jobs have response time zero.
`worstCaseResponseTime` is the extended nonnegative supremum over all admissible
release sequences, work requirements and fixed-priority executions.
`Schedulable` means every such supremum is at most its relative deadline.
`DeadlineMonotonic` gives strictly higher priority to strictly shorter deadlines,
with equal deadlines ordered arbitrarily into distinct priorities.

Sources: N. Audsley, A. Burns, M. Richardson, K. Tindell and A. J. Wellings,
"Applying new scheduling theory to static priority pre-emptive scheduling",
Software Engineering Journal 8(5), 1993, Section 2 and Section 3 glossary,
https://www.math.unipd.it/~tullio/RTS/2009/ABRTW-1993.pdf;
R. I. Davis and A. Burns, "A survey of hard real-time scheduling for multiprocessor
systems", ACM Computing Surveys 43(4), article 35, 2011, Section 2.2,
https://www-users.york.ac.uk/~rd17/papers/MPSurveyv4.9.pdf. -/
public def_wanted constrainedDeadlineSporadicTasks :
  { S : Set Task // ∀ τ, τ ∈ S ↔ τ.D ≤ τ.T }

end Cslib.Scheduling.RealTime.SporadicTasks
