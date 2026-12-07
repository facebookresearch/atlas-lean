/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.BentleyOttmann
public import Mathlib.Data.Tree.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card

/-!
# Bentley–Ottmann intersection reporting

The ordered-dictionary model charges `1 + Nat.clog 2 (k + 1)` for insertion, deletion,
minimum extraction or a neighbour query on at most `k` entries. Coordinates, handles and
arithmetic are unit-cost. Each event pays for one status update, six neighbour queries,
queue operations, and a constant allowance for each newly adjacent pair's crossing calculation.
Initialization inserts the `2n` endpoints. Crossing queue nodes carry deletion handles.

Tree entries, list patches and execution traces specify dictionary calls; their list operations
are not executed or charged as logarithmic algorithms. The reference module's `statusPatch`,
`schedule` and `updateQueue` specify the same local edits, future scheduling and cancellation.
The trace and `reports` observe streamed output and are not retained in the sweep state.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry.BentleyOttmann

namespace ReportingModel

open AnySegments

/-- Inorder view of a binary search tree. -/
def entries {α : Type} : BinaryTree α → List α
  | .nil => []
  | .node a l r => entries l ++ a :: entries r

/-- AVL balance at every subtree. -/
def Balanced {α : Type} : BinaryTree α → Prop
  | .nil => True
  | .node _ l r => Balanced l ∧ Balanced r ∧
      l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1

/-- Retained tree representation, with no accumulated reports. -/
structure TreeState (n : ℕ) where
  position : Option ℝ
  status : BinaryTree (Fin n)
  queue : BinaryTree (Event ℝ n)

/-- List views in the reference algorithm's existing state type. -/
def TreeState.view {n : ℕ} (s : TreeState n) : State ℝ n :=
  ⟨entries s.status, entries s.queue⟩

/-- A future abscissa, measured from the last processed event. -/
def Future {n : ℕ} (s : TreeState n) (x : ℝ) : Prop :=
  s.position = none ∨ ∃ y, s.position = some y ∧ y < x

/-- Bottom-to-top order immediately to the right of an event. -/
def belowRight {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) (x : ℝ)
    (i j : Fin n) : Prop :=
  height S i x < height S j x ∨
    (height S i x = height S j x ∧ slope S i < slope S j)

/-- Crossings scheduled by the reference algorithm's local patch. -/
noncomputable def scheduledEvents {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
    (s : TreeState n) (e : Event ℝ n) : List (Event ℝ n) :=
  match statusPatch S s.view.status e with
  | none => []
  | some patch => patch.added.filterMap (schedule S (eventX S e))

/-- Minimum extraction, a local status patch, cancellation and future scheduling. -/
def Step {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
    (s : TreeState n) (e : Event ℝ n) (t : TreeState n) : Prop :=
  (entries s.queue).head? = some e ∧ Future s (eventX S e) ∧
    t.position = some (eventX S e) ∧
    ∃ rest patch, extractNext S s.view.queue = some (e, rest) ∧
      statusPatch S s.view.status e = some patch ∧
      t.view.status = patch.status ∧
      t.view.queue.Perm (updateQueue S (eventX S e) patch rest)

/-- Ordered-dictionary price in the unit-cost arithmetic model. -/
def dictionaryCost (k : ℕ) : ℕ := 1 + Nat.clog 2 (k + 1)

/-- Status calls, queue extraction and edits, crossing calculations, and streaming. -/
noncomputable def stepWork {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
    (s : TreeState n) (e : Event ℝ n) (t : TreeState n) : ℕ :=
  match statusPatch S s.view.status e with
  | none => 0
  | some patch =>
    let added := scheduledEvents S s e
    1 + 7 * dictionaryCost (max s.status.numNodes t.status.numNodes) +
      (1 + patch.removed.length + added.length) *
        dictionaryCost (s.queue.numNodes + added.length) + 64 * patch.added.length

/-- Insert the endpoint events into an initially empty queue. -/
def initializationWork (n : ℕ) : ℕ :=
  ((List.range (2 * n)).map fun k => 1 + dictionaryCost (k + 1)).sum

/-- A terminating execution; the trace is a specification view. -/
def Executes {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) :
    TreeState n → List (Event ℝ n × TreeState n) → Prop
  | s, [] => s.queue = .nil ∧ s.status = .nil
  | s, (e, t) :: rest => Step S s e t ∧ Executes S t rest

/-- Total dictionary and geometric charges during execution. -/
noncomputable def executionWork {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) :
    TreeState n → List (Event ℝ n × TreeState n) → ℕ
  | _, [] => 0
  | s, (e, t) :: rest => stepWork S s e t + executionWork S t rest

/-- Event-boundary states, including initialization and termination. -/
def states {n : ℕ} (s : TreeState n)
    (trace : List (Event ℝ n × TreeState n)) : List (TreeState n) :=
  s :: trace.map Prod.snd

/-- Observation of streamed crossings, without adding output history to a state. -/
def streamedReports {n : ℕ} (trace : List (Event ℝ n × TreeState n)) : List (ℝ × ℝ) :=
  trace.filterMap fun es => match es.1 with
    | .crossing _ p => some p
    | _ => none

/-- Closed-segment intersections of distinct input members. -/
def intersections {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | ∃ i j, i ≠ j ∧ p ∈ segment ℝ (S i).1 (S i).2 ∩ segment ℝ (S j).1 (S j).2}

/-- Input, trees, deletion handles and traversal workspace, excluding streamed output.
Both tree versions and scheduled events are counted during an update. -/
noncomputable def workingSpace {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
    (s : TreeState n) (e : Event ℝ n) (t : TreeState n) : ℕ :=
  4 * n + 8 * (s.status.numNodes + t.status.numNodes + s.queue.numNodes +
    t.queue.numNodes + (scheduledEvents S s e).length) + s.status.height + t.status.height +
      s.queue.height + t.queue.height + 32

/-- Peak workspace over successive states of the execution. -/
noncomputable def executionSpace {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) :
    TreeState n → List (Event ℝ n × TreeState n) → ℕ
  | _, [] => 0
  | s, (e, t) :: rest => max (workingSpace S s e t) (executionSpace S t rest)

/-- Balanced ordered trees and exactly the future endpoints and consecutive-pair crossings. -/
def Invariant {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) (s : TreeState n) : Prop :=
  Balanced s.status ∧ Balanced s.queue ∧ s.view.status.Nodup ∧
    (match s.position with
     | none => s.view.status = []
     | some x => s.view.status.Pairwise (belowRight S x) ∧
         ∀ i, i ∈ s.view.status ↔ (left S i).1 ≤ x ∧ x < (right S i).1) ∧
    s.view.queue.Nodup ∧
    s.view.queue.Pairwise (fun e f => eventX S e < eventX S f) ∧
    (s.view.queue.filterMap Event.crossingKey).Nodup ∧
    (∀ i, Event.start i ∈ s.view.queue ↔ Future s (left S i).1) ∧
    (∀ i, Event.finish i ∈ s.view.queue ↔ Future s (right S i).1) ∧
    (∀ ij p, Event.crossing ij p ∈ s.view.queue ↔
      ij ∈ adjacentKeys s.view.status ∧ crossingPoint S ij.1 ij.2 = some p ∧ Future s p.1)

end ReportingModel

open ReportingModel

/-- **Bentley–Ottmann plane sweep.** A finite family of closed real-plane segments, with
endpoints in either order, satisfies the four general-position assumptions below. A terminating
left-to-right sweep has balanced bottom-to-top status and an x-ordered future-event queue.
The existing local patches schedule future crossings of newly consecutive pairs and cancel
pending crossings when adjacency ends. There is at most one queued crossing per consecutive
pair and at most `3n` queued events. All `m` intersection points are streamed exactly once.
In the ordered-dictionary, unit-cost arithmetic model above, total work is
`O((n + m) log n)` and working space is `O(n)`, excluding streamed output. The bounds use
`1 + ceil(log₂(n + 1))` and `n + 1` to cover empty and singleton inputs.

The reference `Event`, `State`, `slope`, `reports` and local update functions are reused.
The adjacency prerequisite selects the preceding event whose post-event state already queues
each crossing; right-of-event ordering is specified by `ReportingModel.belowRight`.

Source: David M. Mount, *CMSC 754: Computational Geometry*, University of Maryland, Spring 2020,
Lecture 4, the reporting theorem and deletion of nonadjacent pending crossings:
https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf. -/
theorem_wanted bentleyOttmann_reporting :
    ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ) (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
      (hnonvertical : ∀ i, (S i).1.1 ≠ (S i).2.1)
      (hend : ∀ ⦃i j⦄, i ≠ j →
        (S i).1 ∉ segment ℝ (S j).1 (S j).2 ∧
        (S i).2 ∉ segment ℝ (S j).1 (S j).2)
      (htriple : ∀ ⦃i j k⦄, i ≠ j → j ≠ k → i ≠ k →
        segment ℝ (S i).1 (S i).2 ∩ segment ℝ (S j).1 (S j).2 ∩
          segment ℝ (S k).1 (S k).2 = ∅)
      (hevents : Set.InjOn Prod.fst (segmentSweepEvents S)),
      ∃ (s : TreeState n) (trace : List (Event ℝ n × TreeState n)),
        s.position = none ∧ s.view.status = (initial (K := ℝ) (n := n)).status ∧
        s.view.queue.Perm (initial (K := ℝ) (n := n)).queue ∧ Executes S s trace ∧
        (∀ t ∈ states s trace, Invariant S t ∧ t.queue.numNodes ≤ 3 * n) ∧
        reports S = some (streamedReports trace) ∧
        (streamedReports trace).Nodup ∧
        (∀ p, p ∈ streamedReports trace ↔ p ∈ intersections S) ∧
        (streamedReports trace).length = (intersections S).ncard ∧
        initializationWork n + executionWork S s trace ≤
          C * (n + (intersections S).ncard) * (1 + Nat.clog 2 (n + 1)) ∧
        4 * n + 8 * s.queue.numNodes + s.queue.height + 32 ≤ C * (n + 1) ∧
        executionSpace S s trace ≤ C * (n + 1) ∧
        (∀ (i j : Fin n) (hij : i ≠ j) (p : ℝ × ℝ)
          (hp : p ∈ segment ℝ (S i).1 (S i).2 ∩ segment ℝ (S j).1 (S j).2),
          let q := Classical.choose
            (crossing_segments_adjacent_before_meeting S hnonvertical hend htriple
              hevents hij hp).exists
          ∃ t ∈ states s trace, t.position = some q.1 ∧
            Event.crossing (pairKey i j) p ∈ t.view.queue)

end Cslib.Algorithms.Lean.Geometry.BentleyOttmann
