/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Scheduling.RealTime.SemaphoreBlocking
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs

@[expose] public section

namespace Cslib.Scheduling.RealTime.JobsSharing

structure Trace (n : ℕ) where
  arrival : Fin n → ℝ
  ticket : Fin n → ℕ
  clock : ℕ → ℝ
  running : ℕ → Option (Fin n)

def arrived {n : ℕ} (e : Trace n) (t : ℕ) : Set (Fin n) :=
  {i | e.arrival i ≤ e.clock t}

structure ArrivalProtocol (Resource : Type*) (n : ℕ) where
  extraGuards : Set (Fin n) → (Fin n → ℕ) → Fin n → Set Resource
  rank : Set (Fin n) → (Fin n → ℕ) → Fin n → ℕ

structure Model (Task Resource SharedData : Type*) (n : ℕ) where
  workload : Semaphore.Workload Task Resource n
  protocol : ArrivalProtocol Resource n
  cost : Fin n → ℕ → ℝ
  dataAt : Fin n → ℕ → Option SharedData
  protects : SharedData → Resource

def soloTime (cost : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | p + 1 => soloTime cost p + cost p

def duration {Task Resource SharedData : Type*} {n : ℕ}
    (m : Model Task Resource SharedData n) (i : Fin n)
    (k : Fin (m.workload.code i).count) : ℝ :=
  soloTime (m.cost i) ((m.workload.code i).sec k).leave -
    soloTime (m.cost i) (((m.workload.code i).sec k).enter + 1)

def required {Task Resource SharedData : Type*} {n : ℕ}
    (m : Model Task Resource SharedData n) (a : Set (Fin n))
    (x : Fin n → ℕ) (i : Fin n) : Set Resource :=
  match (m.workload.code i).instruction (x i) with
  | .acquire s => m.protocol.extraGuards a x i ∪ {s}
  | _ => ∅

def enabled {Task Resource SharedData : Type*} {n : ℕ}
    (m : Model Task Resource SharedData n) (a : Set (Fin n))
    (x : Fin n → ℕ) (i : Fin n) : Prop :=
  x i < (m.workload.code i).length ∧ ∀ j, i ≠ j → ∀ k,
    ((m.workload.code j).sec k).Held (x j) →
      ((m.workload.code j).sec k).lock ∉ required m a x i

def first {Task Resource SharedData : Type*} {n : ℕ}
    (m : Model Task Resource SharedData n) (e : Trace n) (t : ℕ) (i : Fin n) : Prop :=
  let a := arrived e t
  let x := Semaphore.service e.running t
  i ∈ a ∧ enabled m a x i ∧ ∀ j, j ∈ a → enabled m a x j →
    m.protocol.rank a x i < m.protocol.rank a x j ∨
      (m.protocol.rank a x i = m.protocol.rank a x j ∧
        (e.arrival i < e.arrival j ∨
          (e.arrival i = e.arrival j ∧ e.ticket i ≤ e.ticket j)))

def admissible {Task Resource SharedData : Type*} {n : ℕ}
    (m : Model Task Resource SharedData n) (e : Trace n) (t : ℕ) : Prop :=
  e.clock 0 = 0 ∧ (∀ i, 0 ≤ e.arrival i) ∧
    (∀ i j, e.arrival i = e.arrival j → e.ticket i = e.ticket j → i = j) ∧
    ∀ u < t, match e.running u with
    | some i => first m e u i ∧
        e.clock (u + 1) = e.clock u + m.cost i (Semaphore.service e.running u i)
    | none => e.clock u < e.clock (u + 1) ∧
        (∀ i, i ∈ arrived e u → ¬ enabled m (arrived e u) (Semaphore.service e.running u) i) ∧
        ∀ i, e.clock u < e.arrival i → e.clock (u + 1) ≤ e.arrival i

def ExtendsTrace {n : ℕ} (e f : Trace n) (t : ℕ) : Prop :=
  f.arrival = e.arrival ∧ f.ticket = e.ticket ∧
    (∀ u < t, f.running u = e.running u) ∧ (∀ u ≤ t, f.clock u = e.clock u)

-- Here “wait”, “blocked” and the beta sets below refer only to release order in this trace
-- model. An unrelated release can precede every later step of a job; if the job cannot step,
-- the implication is vacuous. These tests do not identify the resource that prevents progress.
def waitForExit {Task Resource SharedData : Type*} {n : ℕ}
    (m : Model Task Resource SharedData n) (e : Trace n) (t : ℕ) (i j : Fin n)
    (k : Fin (m.workload.code j).count) : Prop :=
  admissible m e t ∧ i ≠ j ∧ i ∈ arrived e t ∧
    Semaphore.service e.running t i < (m.workload.code i).length ∧
    ((m.workload.code j).sec k).Held (Semaphore.service e.running t j) ∧
    ∀ f u, t ≤ u → ExtendsTrace e f t → admissible m f (u + 1) →
      f.running u = some i → ((m.workload.code j).sec k).leave < Semaphore.service f.running u j

def blocked {Task Resource SharedData : Type*} {n : ℕ}
    (m : Model Task Resource SharedData n) (e : Trace n) (t : ℕ) (i j : Fin n)
    (k : Fin (m.workload.code j).count) : Prop :=
  m.workload.base i < m.workload.base j ∧ waitForExit m e t i j k

def through {Task Resource SharedData : Type*} {n : ℕ}
    (m : Model Task Resource SharedData n) (e : Trace n) (t : ℕ)
    (i j : Fin n) (s : Resource) : Prop :=
  ∃ k, blocked m e t i j k ∧ ((m.workload.code j).sec k).lock = s

def beta {Task Resource SharedData : Type*} {n : ℕ}
    (m : Model Task Resource SharedData n) (i j : Fin n) :
    Set (Fin (m.workload.code j).count) :=
  {k | i < j ∧ ∃ e t, blocked m e t i j k}

def sectionCode {Resource : Type*} (z : Semaphore.Section Resource) : Set ℕ :=
  Set.Icc z.enter z.leave

def betaStar {Task Resource SharedData : Type*} {n : ℕ}
    (m : Model Task Resource SharedData n) (i j : Fin n) :
    Set (Fin (m.workload.code j).count) :=
  {k | k ∈ beta m i j ∧ ∀ l, l ∈ beta m i j →
    ¬ (sectionCode ((m.workload.code j).sec k) ⊂ sectionCode ((m.workload.code j).sec l))}

def betaStarUnion {Task Resource SharedData : Type*} {n : ℕ}
    (m : Model Task Resource SharedData n) (i : Fin n) :
    Set ((j : Fin n) × Fin (m.workload.code j).count) :=
  {z | i < z.1 ∧ z.2 ∈ betaStar m i z.1}

structure Conditions {Task Resource SharedData : Type*} {n : ℕ}
    (m : Model Task Resource SharedData n) : Prop where
  initialPriority : ∀ a x i, x i = 0 → m.protocol.rank a x i = m.workload.base i
  nonnegativeCost : ∀ i p, p < (m.workload.code i).length → 0 ≤ m.cost i p
  guardedData : ∀ i p d, p < (m.workload.code i).length → m.dataAt i p = some d →
    (m.workload.code i).instruction p = .cpu ∧
      ∃ k, let z := (m.workload.code i).sec k
        z.enter < p ∧ p < z.leave ∧ z.lock = m.protects d
  binary : ∀ e t, admissible m e t → ∀ i j, i ≠ j → ∀ k l,
    ((m.workload.code i).sec k).Held (Semaphore.service e.running t i) →
    ((m.workload.code j).sec l).Held (Semaphore.service e.running t j) →
      ((m.workload.code i).sec k).lock ≠ ((m.workload.code j).sec l).lock

/-- **Finite semaphore workloads with arrival-aware dispatch.**
The set of finite semaphore-workload models satisfying the following four conditions:

* A job at instruction counter zero has its task's fixed rank for every arrival set and
  vector of counters.
* Every in-range instruction has nonnegative real cost.
* Every recorded in-range shared-data access is a CPU instruction strictly between the
  acquisition and release of that datum's protecting semaphore.
* At every admissible execution boundary, sections held by distinct jobs have distinct
  semaphores.

Here an admissible execution starts at clock zero with nonnegative arrivals and distinct
arrival tickets among simultaneous arrivals. Each nonidle step runs one arrived, eligible
job, minimising current rank, then arrival time, then ticket, and advances the clock by the
instruction's cost. Eligibility requires an unfinished job and no other holder of a required
semaphore. Only a lock instruction requires semaphores: its own and the protocol's extra
guards. Both guards and ranks may depend on all counters, the arrival set and the job.
An idle step requires no arrived eligible job and advances time strictly without crossing
a future arrival.

Source: L. Sha, R. Rajkumar and J. P. Lehoczky, “Priority inheritance protocols: an approach
to real-time synchronization”, IEEE Transactions on Computers 39(9):1175–1185, 1990,
Section II, for the classical semaphore setting. The trace and dispatch conventions above
specify this particular model. -/
def_wanted jobsSharingBinarySemaphores (Task Resource SharedData : Type*) (n : ℕ) :
    {models : Set (Model Task Resource SharedData n) //
      ∀ m, m ∈ models ↔ Conditions m}

end Cslib.Scheduling.RealTime.JobsSharing
