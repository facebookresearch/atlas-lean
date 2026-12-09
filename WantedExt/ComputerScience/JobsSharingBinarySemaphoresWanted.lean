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

/-- **Jobs sharing binary semaphores.** The set of models consisting of a finite workload,
an arrival-aware protocol, real instruction costs, optional shared-data accesses and their
protecting semaphores, with membership exactly characterized by `Conditions`.
The reused workload numbers jobs by nondecreasing fixed task rank (smaller means higher
priority). Every job at counter zero has its task's rank. The protocol's `rank` and
`extraGuards` depend on the set of arrived jobs, all instruction counters and the queried job.
At P(S), `required` is {S} union the extra guards; at other instructions it is empty.
A job is eligible exactly when unfinished and no other job holds a required semaphore.
Dispatch selects an arrived eligible job of least current rank, then least arrival time,
then least ticket; simultaneous arrivals have distinct tickets. Traces start at time zero
with nonnegative arrivals. Each step executes one indivisible instruction of nonnegative
real cost; preemption is only between instructions. Idle steps occur only when no arrived
job is eligible, advance the clock strictly, and end no later than any future arrival.
There is no self-suspension instruction. Solo instruction times are successive cost sums.

The reused program gives matching P/V endpoints in acquisition order. Sections are disjoint
or properly nested, nested sections use distinct semaphores, and all locks are released
by completion. Shared-data accesses are CPU instructions strictly inside a section of their
protecting semaphore. Distinct jobs cannot hold the same semaphore at an admissible boundary.
Section code is the inclusive endpoint interval; duration is the sum of solo costs strictly
between P and V, excluding the endpoint operations.

`waitForExit e t i j k` holds exactly when the prefix is admissible, i and j are distinct,
i has arrived and is unfinished, section k of j is held, and in every admissible extension
preserving arrivals, tickets, earlier instructions and clocks through t, any next instruction
of i at a boundary u ≥ t is preceded by j's matching V. This universal condition also applies
when no such instruction is possible. Blocking is exactly this relation with the owner of
strictly lower base priority; waiting for higher or equal base priority is not blocking.
Blocking through S additionally requires that the owner's section uses S. For j > i,
βᵢⱼ comprises precisely sections that block i at some admissible prefix; β*ᵢⱼ retains exactly
those not strictly contained in another member. β*ᵢ is their union, retaining owner tags.

Source: L. Sha, R. Rajkumar and J. P. Lehoczky, “Priority inheritance protocols: an approach
to real-time synchronization”, IEEE Transactions on Computers 39(9):1175–1185, 1990,
Section II. -/
def_wanted jobsSharingBinarySemaphores (Task Resource SharedData : Type*) (n : ℕ) :
    {models : Set (Model Task Resource SharedData n) //
      ∀ m, m ∈ models ↔ Conditions m}

end Cslib.Scheduling.RealTime.JobsSharing
