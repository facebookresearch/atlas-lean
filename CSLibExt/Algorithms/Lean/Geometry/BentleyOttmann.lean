/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.SegmentSweepAdjacency
public import Mathlib.Data.Nat.Log

/-!
# Bentley–Ottmann sweep for reporting segment intersections

A bottom-to-top status list and a queue of future events implement the three local updates of
Bentley–Ottmann. When a pair stops being adjacent, its pending crossing is canceled; only newly
adjacent pairs are tested. The crossing itself is emitted to a caller-supplied accumulator, not
retained in the sweep state. The list-based interpreter does not provide logarithmic operations.

Source: David M. Mount, *CMSC 754: Computational Geometry*, Spring 2020, Lecture 4, pp. 25–29,
including the event-processing algorithm and Fig. 24:
<https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry.BentleyOttmann

universe u v

open AnySegments

variable {K : Type u} {n : ℕ}

/-- A crossing key lists the smaller segment index first, independently of the vertical order. -/
def pairKey (i j : Fin n) : Fin n × Fin n := (min i j, max i j)

/-- The crossing key is unchanged when the two segment indices are exchanged. -/
theorem pairKey_comm (i j : Fin n) : pairKey i j = pairKey j i := by
  simp only [pairKey, min_comm i j, max_comm i j]

/-- The sweep processes the left and right endpoints and the scheduled crossings.
A crossing stores its ordered index key and its exact point. -/
inductive Event (K : Type u) (n : ℕ) where
  | start (i : Fin n)
  | finish (i : Fin n)
  | crossing (key : Fin n × Fin n) (point : K × K)
  deriving DecidableEq

/-- The queue and the bottom-to-top status, without any accumulated reports. -/
structure State (K : Type u) (n : ℕ) where
  status : List (Fin n)
  queue : List (Event K n)
  deriving DecidableEq

/-- A new status with the keys of the adjacencies destroyed and created by one event. -/
structure Patch (n : ℕ) where
  status : List (Fin n)
  removed : List (Fin n × Fin n)
  added : List (Fin n × Fin n)
  deriving DecidableEq

/-- The singleton crossing key of a pair of existing neighbours, or the empty list
if one of the neighbours does not exist. -/
def link (i j : Option (Fin n)) : List (Fin n × Fin n) :=
  match i, j with
  | some a, some b => [pairKey a b]
  | _, _ => []

/-- A link describes at most one adjacency. -/
theorem link_length_le (i j : Option (Fin n)) : (link i j).length ≤ 1 := by
  cases i <;> cases j <;> simp [link]

section Geometry

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (S : Fin n → (K × K) × (K × K))

/-- The general-position assumptions for a real segment sweep. Endpoints are distinct from
endpoints and interiors of other segments; no segment is vertical. No three distinct segments
meet, and the abscissa separates distinct endpoint and crossing points. -/
structure GeneralPosition {m : ℕ} (X : Fin m → (ℝ × ℝ) × (ℝ × ℝ)) : Prop where
  nonvertical : ∀ i, (X i).1.1 ≠ (X i).2.1
  endpoints : ∀ ⦃i j⦄, i ≠ j →
    (X i).1 ∉ segment ℝ (X j).1 (X j).2 ∧ (X i).2 ∉ segment ℝ (X j).1 (X j).2
  noTriple : ∀ ⦃i j k⦄, i ≠ j → j ≠ k → i ≠ k →
    segment ℝ (X i).1 (X i).2 ∩ segment ℝ (X j).1 (X j).2 ∩ segment ℝ (X k).1 (X k).2 = ∅
  distinctEventX : Set.InjOn Prod.fst (segmentSweepEvents X)

/-- Slope of the line through the normalized endpoints of a nonvertical segment. -/
def slope (i : Fin n) : K :=
  ((right S i).2 - (left S i).2) / ((right S i).1 - (left S i).1)

/-- The height of the supporting line of segment `i` at `x`. -/
def height (i : Fin n) (x : K) : K := lineY (left S i) (right S i) x

/-- Compute the proper crossing of two nonvertical segments, if any. Equal slopes have no
proper crossing. Otherwise the line intersection has abscissa `(b₂ - b₁) / (m₁ - m₂)`,
where `m` is slope and `b` is height at zero. Both abscissa intervals are tested strictly;
endpoint coincidences and collinear overlaps are not reported. -/
def crossingPoint (i j : Fin n) : Option (K × K) :=
  if slope S i = slope S j then none
  else
    let x := (height S j 0 - height S i 0) / (slope S i - slope S j)
    if (left S i).1 < x ∧ x < (right S i).1 ∧ (left S j).1 < x ∧ x < (right S j).1 then
      some (x, height S i x)
    else none

private theorem height_sub_height (i j : Fin n) (x : K) :
    height S i x - height S j x = height S i 0 - height S j 0 + x * (slope S i - slope S j) := by
  have hi : height S i x - height S i 0 = x * slope S i := by
    simpa only [height, slope, sub_zero] using lineY_sub (left S i) (right S i) x 0
  have hj : height S j x - height S j 0 = x * slope S j := by
    simpa only [height, slope, sub_zero] using lineY_sub (left S j) (right S j) x 0
  linear_combination hi - hj

/-- A computed crossing is exactly a common point of the two support lines at an abscissa
strictly between both pairs of endpoints, with distinct slopes. -/
theorem crossingPoint_eq_some_iff {i j : Fin n} {z : K × K} :
    crossingPoint S i j = some z ↔
      slope S i ≠ slope S j ∧
        ((left S i).1 < z.1 ∧ z.1 < (right S i).1 ∧ (left S j).1 < z.1 ∧ z.1 < (right S j).1) ∧
        z.2 = height S i z.1 ∧ z.2 = height S j z.1 := by
  by_cases hsl : slope S i = slope S j
  · simp [crossingPoint, hsl]
  let x := (height S j 0 - height S i 0) / (slope S i - slope S j)
  have hmul : x * (slope S i - slope S j) = height S j 0 - height S i 0 :=
    (eq_div_iff (sub_ne_zero.mpr hsl)).mp rfl
  have hh : height S i x = height S j x := by
    apply sub_eq_zero.mp
    rw [height_sub_height, hmul]
    ring
  have hf : crossingPoint S i j =
      if (left S i).1 < x ∧ x < (right S i).1 ∧ (left S j).1 < x ∧ x < (right S j).1 then
        some (x, height S i x)
      else none := by
    simp [crossingPoint, hsl, x]
  rw [hf]
  constructor
  · intro h
    split at h
    · next hb =>
      have he := Option.some.inj h
      subst z
      exact ⟨hsl, hb, rfl, hh⟩
    · contradiction
  · rintro ⟨_, hb, hzi, hzj⟩
    have hx : z.1 = x := by
      apply (eq_div_iff (sub_ne_zero.mpr hsl)).mpr
      have he := height_sub_height S i j z.1
      rw [← hzi, ← hzj, sub_self] at he
      linear_combination -he
    have hx' : (x, height S i x) = z := Prod.ext hx.symm (by simpa only [← hx] using hzi.symm)
    have hb' : (left S i).1 < x ∧ x < (right S i).1 ∧ (left S j).1 < x ∧ x < (right S j).1 :=
      hx ▸ hb
    simp [hb', hx']

/-- A point returned by `crossingPoint` belongs to both closed segments. The strict tests in
`crossingPoint_eq_some_iff` additionally exclude their endpoints. -/
theorem crossingPoint_sound {i j : Fin n} {z : K × K} (hz : crossingPoint S i j = some z) :
    z ∈ segment K (S i).1 (S i).2 ∩ segment K (S j).1 (S j).2 := by
  obtain ⟨_, ⟨hli, hri, hlj, hrj⟩, hzi, hzj⟩ := (crossingPoint_eq_some_iff S).mp hz
  constructor
  · rw [← segment_left_right (S := S) i]
    exact (mem_segment_iff_lineY (hli.trans hri)).mpr ⟨hli.le, hri.le, hzi⟩
  · rw [← segment_left_right (S := S) j]
    exact (mem_segment_iff_lineY (hlj.trans hrj)).mpr ⟨hlj.le, hrj.le, hzj⟩

/-- The abscissa of an endpoint or crossing event. -/
def eventX : Event K n → K
  | .start i => (left S i).1
  | .finish i => (right S i).1
  | .crossing _ z => z.1

/-- Take a minimum-abscissa event and the queue with that occurrence removed. Within an
abscissa tie this reference queue chooses the first occurrence; general position rules out ties
between distinct event points. -/
def extractNext : List (Event K n) → Option (Event K n × List (Event K n))
  | [] => none
  | e :: es =>
    match extractNext es with
    | none => some (e, es)
    | some (next, rest) =>
      if eventX S e ≤ eventX S next then some (e, es) else some (next, e :: rest)

omit [Field K] [IsStrictOrderedRing K] in
private theorem extractNext_eq_none_iff {queue : List (Event K n)} :
    extractNext S queue = none ↔ queue = [] := by
  cases queue with
  | nil => simp [extractNext]
  | cons e es =>
    cases h : extractNext S es with
    | none => simp [extractNext, h]
    | some p =>
      obtain ⟨a, suffix⟩ := p
      simp only [extractNext, h]
      split <;> simp

omit [Field K] [IsStrictOrderedRing K] in
/-- A successful extraction permutes the queue into the minimum event followed by the rest.
In particular no other occurrence is dropped. -/
theorem extractNext_spec {queue rest : List (Event K n)} {next : Event K n}
    (h : extractNext S queue = some (next, rest)) :
    List.Perm (next :: rest) queue ∧ ∀ event ∈ queue, eventX S next ≤ eventX S event := by
  induction queue generalizing next rest with
  | nil => simp [extractNext] at h
  | cons e es ih =>
    cases ht : extractNext S es with
    | none =>
      have hempty : es = [] := (extractNext_eq_none_iff S).mp ht
      simp only [extractNext, ht, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      subst es
      exact ⟨List.Perm.rfl, by simp⟩
    | some p =>
      obtain ⟨a, suffix⟩ := p
      obtain ⟨hperm, hmin⟩ := ih ht
      simp only [extractNext, ht] at h
      split at h
      · next hea =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨List.Perm.rfl, ?_⟩
        intro event hevent
        rcases List.mem_cons.mp hevent with rfl | hmem
        · exact le_rfl
        · exact hea.trans (hmin event hmem)
      · next hea =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨(List.Perm.swap e a suffix).trans (hperm.cons e), ?_⟩
        intro event hevent
        rcases List.mem_cons.mp hevent with rfl | hmem
        · exact le_of_lt (lt_of_not_ge hea)
        · exact hmin event hmem

/-- For a start, insert at the height of the endpoint. For a finish, remove the segment and
join its neighbours. For a crossing, swap the two consecutive segments in the status; the link
between them retains its canonical key, but that event has already been extracted.
A finish with no matching segment or a crossing with no matching adjacency is rejected. -/
def statusPatch (status : List (Fin n)) : Event K n → Option (Patch n)
  | .start i =>
    let below := status.takeWhile (fun j => AnySegments.below S j (left S i))
    let above := status.dropWhile (fun j => AnySegments.below S j (left S i))
    let a := below.getLast?
    let b := above.head?
    some ⟨below ++ i :: above, link a b, link a (some i) ++ link (some i) b⟩
  | .finish i =>
    let below := status.takeWhile (· != i)
    match status.dropWhile (· != i) with
    | [] => none
    | _ :: above =>
      let a := below.getLast?
      let b := above.head?
      some ⟨below ++ above, link a (some i) ++ link (some i) b, link a b⟩
  | .crossing ij _ =>
    let outside (k : Fin n) := k != ij.1 && k != ij.2
    let below := status.takeWhile outside
    match status.dropWhile outside with
    | i :: j :: above =>
      if pairKey i j = ij then
        let a := below.getLast?
        let b := above.head?
        some ⟨below ++ j :: i :: above, link a (some i) ++ link (some j) b,
          link a (some j) ++ link (some i) b⟩
      else none
    | _ => none

/-- Endpoint events survive adjacency cancellation; a crossing survives exactly when its
canonical key is not in the list of broken adjacencies. -/
def keepEvent (removed : List (Fin n × Fin n)) : Event K n → Bool
  | .start _ | .finish _ => true
  | .crossing ij _ => !(removed.contains ij)

omit [IsStrictOrderedRing K] in
/-- The two update lists of a successful event each have at most two entries. This bounds
adjacency deletions and crossing tests, not the search cost of the list-backed interpreter. -/
theorem statusPatch_edit_bound {status : List (Fin n)} {event : Event K n} {patch : Patch n}
    (h : statusPatch S status event = some patch) :
    patch.removed.length ≤ 2 ∧ patch.added.length ≤ 2 := by
  have one (i j : Option (Fin n)) : (link i j).length ≤ 2 := (link_length_le i j).trans (by decide)
  have two (a b c d : Option (Fin n)) : (link a b ++ link c d).length ≤ 2 := by
    simpa only [List.length_append] using Nat.add_le_add (link_length_le a b) (link_length_le c d)
  cases event with
  | start i =>
    simp only [statusPatch, Option.some.injEq] at h
    subst patch
    exact ⟨one _ _, two _ _ _ _⟩
  | finish i =>
    simp only [statusPatch] at h
    split at h
    · contradiction
    · have hh := Option.some.inj h
      subst patch
      exact ⟨two _ _ _ _, one _ _⟩
  | crossing ij p =>
    simp only [statusPatch] at h
    split at h
    · split at h
      · have hh := Option.some.inj h
        subst patch
        exact ⟨two _ _ _ _, two _ _ _ _⟩
      · contradiction
    · contradiction

/-- Schedule the crossing of a newly adjacent pair only if it lies strictly ahead of the sweep. -/
def schedule (x : K) (ij : Fin n × Fin n) : Option (Event K n) :=
  (crossingPoint S ij.1 ij.2).bind fun p =>
    if x < p.1 then some (.crossing ij p) else none

/-- Cancel crossings of broken adjacencies, and add only strictly future crossings of the new
adjacencies. Existing events that survive cancellation are not recomputed. -/
def updateQueue (x : K) (patch : Patch n) (rest : List (Event K n)) : List (Event K n) :=
  rest.filter (keepEvent patch.removed) ++ patch.added.filterMap (schedule S x)

/-- One reference sweep step. `none` means either an empty queue or an invalid status event.
Given a next state, the accompanying output is a point only for a crossing event. -/
def step (state : State K n) : Option (State K n × Option (K × K)) :=
  (extractNext S state.queue).bind fun (event, rest) =>
    (statusPatch S state.status event).map fun patch =>
      let report := match event with
        | .crossing _ z => some z
        | _ => none
      (⟨patch.status, updateQueue S (eventX S event) patch rest⟩, report)

/-- Every crossing in the queue carries the actual point computed from its pair of segments. -/
def CrossingQueueSound (queue : List (Event K n)) : Prop :=
  ∀ ij z, Event.crossing ij z ∈ queue → crossingPoint S ij.1 ij.2 = some z

omit [IsStrictOrderedRing K] in
private theorem schedule_spec {x : K} {ij ab : Fin n × Fin n} {z : K × K}
    (h : schedule S x ij = some (.crossing ab z)) : ij = ab ∧ crossingPoint S ab.1 ab.2 = some z :=
  by
    cases hz : crossingPoint S ij.1 ij.2 with
    | none => simp [schedule, hz] at h
    | some p =>
      simp only [schedule, hz, Option.bind_some] at h
      split at h
      · obtain ⟨rfl, rfl⟩ := Event.crossing.inj (Option.some.inj h)
        exact ⟨rfl, hz⟩
      · contradiction

omit [IsStrictOrderedRing K] in
private theorem updateQueue_crossings_sound (x : K) (patch : Patch n) (rest : List (Event K n))
    (h : CrossingQueueSound S rest) : CrossingQueueSound S (updateQueue S x patch rest) := by
  intro ij z hz
  rw [updateQueue, List.mem_append] at hz
  rcases hz with hmem | hmem
  · exact h ij z (List.mem_filter.mp hmem).1
  · obtain ⟨ab, _, hab⟩ := List.mem_filterMap.mp hmem
    exact (schedule_spec S hab).2

/-- A sound queue stays sound through a successful step, and any reported point belongs to
both segments of a distinct pair. This does not require completeness of the event queue. -/
theorem step_sound {state after : State K n} {report : Option (K × K)}
    (hqueue : CrossingQueueSound S state.queue) (hstep : step S state = some (after, report)) :
    CrossingQueueSound S after.queue ∧ ∀ z, report = some z →
      ∃ i j, i ≠ j ∧ z ∈ segment K (S i).1 (S i).2 ∩ segment K (S j).1 (S j).2 := by
  cases hex : extractNext S state.queue with
  | none => simp [step, hex] at hstep
  | some p =>
    obtain ⟨e, rest⟩ := p
    obtain ⟨hperm, _⟩ := extractNext_spec S hex
    have hrest : CrossingQueueSound S rest := fun ij z hz =>
      hqueue ij z (hperm.mem_iff.mp (List.mem_cons_of_mem _ hz))
    cases hp : statusPatch S state.status e with
    | none => simp [step, hex, hp] at hstep
    | some patch =>
      simp only [step, hex, hp, Option.bind_some, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl⟩ := hstep
      refine ⟨updateQueue_crossings_sound S _ _ _ hrest, ?_⟩
      intro z hz
      cases e with
      | start i => contradiction
      | finish i => contradiction
      | crossing ij p =>
        have hc := hqueue ij p (hperm.mem_iff.mp (List.mem_cons_self ..))
        have hne : ij.1 ≠ ij.2 := fun he =>
          (crossingPoint_eq_some_iff S |>.mp hc).1 (congrArg (slope S) he)
        cases Option.some.inj hz
        exact ⟨ij.1, ij.2, hne, crossingPoint_sound S hc⟩

end Geometry

/-- The canonical keys of consecutive pairs of a bottom-to-top status list. -/
def adjacentKeys (status : List (Fin n)) : List (Fin n × Fin n) :=
  List.zipWith pairKey status (status.drop 1)

/-- A status has one link between each pair of consecutive entries. -/
theorem adjacentKeys_length (status : List (Fin n)) :
    (adjacentKeys status).length = status.length - 1 := by
  simp [adjacentKeys]

/-- The key of a queued crossing event; an endpoint carries no crossing key. -/
def Event.crossingKey : Event K n → Option (Fin n × Fin n)
  | .crossing ij _ => some ij
  | _ => none

/-- The pending endpoint events, excluding all crossings. -/
def pendingEndpoints (queue : List (Event K n)) : List (Event K n) :=
  queue.filter fun event => event.crossingKey.isNone

/-- Every queued event is counted either as an endpoint or by its crossing key. -/
theorem queue_length_eq (queue : List (Event K n)) :
    queue.length =
      (pendingEndpoints queue).length + (queue.filterMap Event.crossingKey).length := by
  induction queue with
  | nil => rfl
  | cons event rest ih =>
    cases event <;>
      simp only [pendingEndpoints, List.filter_cons, List.filterMap_cons, Event.crossingKey,
        Option.isNone_none, Option.isNone_some, Bool.false_eq_true, ite_false, ite_true,
        List.length_cons] at ih ⊢ <;> omega

/-- The sweep uses at most `4 * n` live status and queue slots whenever the status has no
repeated indices, there are at most `2 * n` pending endpoints, and the queued crossings have
distinct keys of consecutive status pairs. The bound excludes the caller's accumulator. -/
theorem live_slots_le (state : State K n) (hstatus : state.status.Nodup)
    (hend : (pendingEndpoints state.queue).length ≤ 2 * n)
    (hkeys : (state.queue.filterMap Event.crossingKey).Nodup)
    (hlinks : state.queue.filterMap Event.crossingKey ⊆ adjacentKeys state.status) :
    state.status.length + state.queue.length ≤ 4 * n := by
  have hstatus' : state.status.length ≤ n := by
    have hs : state.status ⊆ List.finRange n := fun {i} _ => List.mem_finRange i
    simpa using hstatus.length_le_of_subset hs
  have hcross := hkeys.length_le_of_subset hlinks
  rw [adjacentKeys_length] at hcross
  rw [queue_length_eq]
  omega

/-- The initial status is empty and the queue contains only the two endpoints of each segment. -/
def initial : State K n :=
  ⟨[], (List.finRange n).map Event.start ++ (List.finRange n).map Event.finish⟩

/-- Exactly two pending endpoints per input segment at initialization. -/
theorem initial_queue_length : (initial (K := K) (n := n)).queue.length = 2 * n := by
  simp [initial, two_mul]

section Trace

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (S : Fin n → (K × K) × (K × K))

/-- A completed execution of the reference sweep records the extracted events in order and
counts the broken and new adjacencies in the actual status patches. -/
inductive Execution : State K n → List (Event K n) → ℕ → Prop where
  | done {s} (empty : s.queue = []) : Execution s [] 0
  | next {s event rest patch events edits}
      (extract : extractNext S s.queue = some (event, rest))
      (update : statusPatch S s.status event = some patch)
      (later : Execution ⟨patch.status, updateQueue S (eventX S event) patch rest⟩ events edits) :
      Execution s (event :: events) (edits + patch.removed.length + patch.added.length)

omit [IsStrictOrderedRing K] in
/-- One sweep event accounts for at most four local adjacency edits in the actual execution. -/
theorem Execution.edits_le {s : State K n} {events : List (Event K n)} {edits : ℕ}
    (h : Execution S s events edits) : edits ≤ 4 * events.length := by
  induction h with
  | done => simp
  | next _ update _ ih =>
    obtain ⟨hr, ha⟩ := statusPatch_edit_bound S update
    simp only [List.length_cons]
    omega

/-- The abstract charge for a run with `steps` extracted events and `edits` local adjacency
changes. Allow `2 * n` endpoint insertions, six operations per event (one extraction and up to
five status operations), and two operations per local edit (a queue operation and a crossing
calculation or key lookup). Each is charged `1 + ⌈log₂ (n + 1)⌉`. This is the unit-cost arithmetic
and logarithmic data-structure model, not the cost of scanning the reference lists. -/
def abstractWork (n steps edits : ℕ) : ℕ :=
  (2 * n + 6 * steps + 2 * edits) * (1 + Nat.clog 2 (n + 1))

omit [IsStrictOrderedRing K] in
/-- For an execution of `m ≥ 2 * n` events, the abstract charge `abstractWork n m edits` is at
most `15 * m * (1 + ⌈log₂ (n + 1)⌉)`, where `edits` counts its broken and new adjacencies. -/
theorem Execution.abstractWork_le {s : State K n} {events : List (Event K n)} {edits : ℕ}
    (h : Execution S s events edits) (hend : 2 * n ≤ events.length) :
    abstractWork n events.length edits ≤ 15 * events.length * (1 + Nat.clog 2 (n + 1)) := by
  have he := h.edits_le
  unfold abstractWork
  apply Nat.mul_le_mul_right
  omega

/-- A state is reachable if it is the initial state or follows a reachable state by a successful
reference step. This includes the initial state and the empty queue at termination. -/
inductive Reachable : State K n → Prop where
  | initial : Reachable initial
  | next {s after report} (earlier : Reachable s) (h : step S s = some (after, report)) :
      Reachable after

end Trace

section Interpreter

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (S : Fin n → (K × K) × (K × K))
variable {β : Type v} (emit : β → K × K → β)

/-- Interpret at most the given number of events; the accumulator is updated only on a crossing.
Return `none` if a step is invalid or the fuel runs out before the queue is empty. -/
def runFuel : ℕ → State K n → β → Option β
  | 0, state, acc => if state.queue.isEmpty then some acc else none
  | fuel + 1, state, acc =>
    if state.queue.isEmpty then some acc
    else (step S state).bind fun (after, report) =>
      runFuel fuel after (report.elim acc (emit acc))

/-- Stream the crossing points of the reference sweep to `emit`. Fuel allows two endpoints per
segment and up to `n * n` crossings, which bounds the number of distinct pairs of segment indices.
The return type exposes failure explicitly rather than silently truncating the reports. -/
def sweep (acc : β) : Option β := runFuel S emit (2 * n + n * n) initial acc

/-- Starting from a state whose queued crossings carry their computed points
(`CrossingQueueSound`), a successful run preserves any accumulator property that holds initially
and is preserved when fed an intersection of two distinct input segments. -/
theorem runFuel_preserves {P : β → Prop}
    (hemit : ∀ a z i j, P a → i ≠ j →
      z ∈ segment K (S i).1 (S i).2 ∩ segment K (S j).1 (S j).2 → P (emit a z))
    {fuel : ℕ} {state : State K n} {acc result : β}
    (hq : CrossingQueueSound S state.queue) (ha : P acc)
    (h : runFuel S emit fuel state acc = some result) : P result := by
  induction fuel generalizing state acc with
  | zero =>
    unfold runFuel at h
    split at h
    · exact Option.some.inj h ▸ ha
    · contradiction
  | succ fuel ih =>
    unfold runFuel at h
    split at h
    · exact Option.some.inj h ▸ ha
    · cases hs : step S state with
      | none => simp [hs] at h
      | some pair =>
        obtain ⟨after, point⟩ := pair
        obtain ⟨hq', hpoint⟩ := step_sound S hq hs
        simp only [hs, Option.bind_some] at h
        cases point with
        | none => exact ih hq' ha h
        | some z =>
          obtain ⟨i, j, hij, hz⟩ := hpoint z rfl
          exact ih hq' (hemit acc z i j ha hij hz) h

/-- The caller can collect reports in abscissa order by consing onto a list and reversing it
once the sweep returns. This observation function materializes the output; `sweep` does not. -/
def reports : Option (List (K × K)) :=
  (sweep S (fun xs z => z :: xs) []).map List.reverse

/-- Every point reported by the reference sweep is a genuine intersection of distinct input
segments, whether or not the input is in general position. -/
theorem reports_sound {points : List (K × K)} (h : reports S = some points) :
    ∀ z ∈ points, ∃ i j, i ≠ j ∧
      z ∈ segment K (S i).1 (S i).2 ∩ segment K (S j).1 (S j).2 := by
  have hinit : CrossingQueueSound S (initial (K := K) (n := n)).queue := by
    intro ij z hz
    simp [initial] at hz
  unfold reports at h
  cases hs : sweep S (fun xs z => z :: xs) [] with
  | none => simp [hs] at h
  | some xs =>
    have he : xs.reverse = points := by simpa [hs] using h
    subst points
    intro z hz
    have hp : ∀ p ∈ xs, ∃ i j, i ≠ j ∧
        p ∈ segment K (S i).1 (S i).2 ∩ segment K (S j).1 (S j).2 := by
      apply runFuel_preserves S (fun ps p => p :: ps) _ hinit _ hs
      · intro a p i j ha hij hmem q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨i, j, hij, hmem⟩
        · exact ha q hq
      · simp
    exact hp z (List.mem_reverse.mp hz)

end Interpreter

end Cslib.Algorithms.Lean.Geometry.BentleyOttmann
