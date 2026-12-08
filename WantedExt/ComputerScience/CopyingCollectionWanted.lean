/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.GarbageCollection.MarkPhase
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Equiv.Defs

@[expose] public section

set_option autoImplicit false

namespace Cslib.GarbageCollection.Copying

open Cslib.IMP

/-- To-space addresses are word offsets. Each object has one header word followed by its
pointer fields. `Sum.inl` denotes a from-space pointer; `Sum.inr` denotes a to-space pointer.
The allocation log records original cells in allocation order. -/
structure State (Cell : Type*) where
  forward : Cell → Option Nat
  memory : Nat → Option (List (Sum Cell Nat))
  allocations : List (Cell × Nat)
  roots : List Nat
  scan : Nat
  next : Nat
  activeHalf : Bool
  finished : Bool
  work : Nat

/-- Fresh to-space and no forwarding pointers. The active half initially contains from-space. -/
def initial {Cell : Type*} (half : Bool) : State Cell :=
  ⟨fun _ => none, fun _ => none, [], [], 0, 0, half, false, 0⟩

/-- Reuse a forwarding pointer, or append an object and install its forwarding pointer.
Charge one lookup; a new object additionally costs four bookkeeping operations and one copy
per pointer field. Maps, pointer arithmetic and allocation-log appends have unit cost. -/
def evacuate {Cell : Type*} [DecidableEq Cell] (capacity : Nat)
    (pointers : Cell → List Cell) (u : Cell) (s : State Cell) : Option (Nat × State Cell) :=
  match s.forward u with
  | some b => some (b, { s with work := s.work + 1 })
  | none =>
    let fields := (pointers u).map Sum.inl
    if s.next + 1 + fields.length ≤ capacity then
      let b := s.next
      some (b, { s with
        forward := Function.update s.forward u (some b)
        memory := Function.update s.memory b (some fields)
        allocations := s.allocations ++ [(u, b)]
        next := b + 1 + fields.length
        work := s.work + 5 + fields.length })
    else none

/-- Copy roots in their supplied order, charging one root-pointer write per root. -/
def evacuateRoots {Cell : Type*} [DecidableEq Cell] (capacity : Nat)
    (pointers : Cell → List Cell) : List Cell → State Cell → Option (State Cell)
  | [], s => some s
  | u :: us, s => do
    let (b, t) ← evacuate capacity pointers u s
    evacuateRoots capacity pointers us
      { t with roots := t.roots ++ [b], work := t.work + 1 }

/-- Scan fields in order, evacuating from-space targets and charging one field rewrite.
Repeated targets remain repeated fields and reuse the same forwarding pointer. -/
def rewrite {Cell : Type*} [DecidableEq Cell] (capacity : Nat)
    (pointers : Cell → List Cell) :
    List (Sum Cell Nat) → State Cell → Option (List (Sum Cell Nat) × State Cell)
  | [], s => some ([], s)
  | Sum.inl u :: fields, s => do
    let (b, t) ← evacuate capacity pointers u s
    let (rest, t') ← rewrite capacity pointers fields { t with work := t.work + 1 }
    pure (Sum.inr b :: rest, t')
  | Sum.inr b :: fields, s => do
    let (rest, t) ← rewrite capacity pointers fields { s with work := s.work + 1 }
    pure (Sum.inr b :: rest, t)

/-- Scan the next object, or finish at `scan = next` and exchange semispace roles.
Charge one operation for each scan advance or the final stop and exchange. -/
def step {Cell : Type*} [DecidableEq Cell] (capacity : Nat)
    (pointers : Cell → List Cell) (s : State Cell) : Option (State Cell) :=
  if s.finished then some s
  else if s.scan = s.next then
    some { s with finished := true, activeHalf := !s.activeHalf, work := s.work + 1 }
  else do
    let fields ← s.memory s.scan
    let (fields', t) ← rewrite capacity pointers fields s
    pure { t with
      memory := Function.update t.memory s.scan (some fields')
      scan := s.scan + 1 + fields.length
      work := t.work + 1 }

/-- A bounded prefix of the actual scanning execution; failure means capacity or memory failure. -/
def steps {Cell : Type*} [DecidableEq Cell] (capacity : Nat)
    (pointers : Cell → List Cell) : Nat → State Cell → Option (State Cell)
  | 0, s => some s
  | n + 1, s => do
    let t ← step capacity pointers s
    steps capacity pointers n t

/-- Copy roots first, then perform the requested number of Cheney scan steps. -/
def run {Cell : Type*} [DecidableEq Cell] (capacity : Nat)
    (pointers : Cell → List Cell) (roots : List Cell) (half : Bool)
    (n : Nat) : Option (State Cell) := do
  let s ← evacuateRoots capacity pointers roots (initial half)
  steps capacity pointers n s

/-- The addresses of object headers allocated in to-space. -/
def addresses {Cell : Type*} (s : State Cell) : Finset Nat :=
  (s.allocations.map Prod.snd).toFinset

/-- The to-space heap becomes the mutator's heap when the semispaces exchange roles. -/
def heap {Cell : Type*} (s : State Cell) : HeapGraph Nat where
  cells := addresses s
  graph := ⟨fun u v => ∃ fields, s.memory u.val = some fields ∧ Sum.inr v.val ∈ fields⟩
  roots := {b | b.val ∈ s.roots}

/-- Reachable cells of the existing heap model, used only for specification and cost analysis. -/
noncomputable def liveCells {Addr : Type*} [DecidableEq Addr]
    (H : HeapGraph Addr) : Finset {a // a ∈ H.cells} := by
  classical
  exact Finset.univ.filter H.Reachable

/-- Number of live pointer fields, counting multiplicity, rather than distinct graph edges. -/
noncomputable def pointerCount {Addr : Type*} [DecidableEq Addr] (H : HeapGraph Addr)
    (pointers : {a // a ∈ H.cells} → List {a // a ∈ H.cells}) : Nat :=
  ∑ u ∈ liveCells H, (pointers u).length

/-- Black objects precede `scan` and have rewritten fields; gray objects start at or after
`scan` and retain their original from-space fields. Forwarding records the allocation log. -/
def Invariant {Cell : Type*} (pointers : Cell → List Cell) (s : State Cell) : Prop :=
  s.scan ≤ s.next ∧
  (∀ u b, (u, b) ∈ s.allocations ↔ s.forward u = some b) ∧
  (∀ u b, (u, b) ∈ s.allocations → b < s.next ∧
    (b < s.scan →
      s.memory b = ((pointers u).mapM s.forward).map (List.map Sum.inr)) ∧
    (s.scan ≤ b → s.memory b = some ((pointers u).map Sum.inl)))

/-- **Correctness of Cheney's breadth-first copying collection.** On a fixed finite heap,
`pointers` lists exactly the successors, permitting repeated pointer fields, and `roots`
enumerates the root cells without duplicates. A semispace has enough words for every reachable
object: one header word plus its pointer fields. The mutator is stopped during collection;
there are no payloads in this heap model. These representation and capacity conditions make
explicit the sequential semispace setting of the sources.

Copying roots and scanning appended objects terminates, copying exactly the reachable cells,
once each. The forwarding map gives a bijection to the new heap, preserves and reflects edges,
roots and finite pointer walks, and preserves every ordered pointer field. Every new cell is
reachable. Thus the mutator-observable rooted heap is preserved up to this renaming.

The charged work uses the unit-cost operations specified by `evacuate`, `evacuateRoots`,
`rewrite` and `step`; it excludes enumeration of the input representation and specification-only
computations of `liveCells` and `pointerCount`. It is at most one plus seven operations per live
cell plus three per live pointer field, independently of unreachable allocated cells. This is
an abstract random-access memory cost, not the running time of Lean's lists or function updates.
Objects pack consecutive, disjoint word intervals starting at zero, with no gaps. Empty heaps
and root sets, loops and cycles are allowed.

Sources: A. C. Myers, *Memory Management and Garbage Collection*, Cornell CS 4120 (2022),
section “Copying collection”; P. R. Wilson, *Uniprocessor garbage collection techniques*,
IWMM 92, LNCS 637, extended version, §2.4. The reachability prerequisite is
`Cslib.GarbageCollection.mark_phase_correct`; its whole-heap successor enumeration is not used
as the copying algorithm or as the cost model. -/
theorem_wanted copying_collection_correct {Addr : Type*} [DecidableEq Addr]
    (H : HeapGraph Addr)
    (pointers : {a // a ∈ H.cells} → List {a // a ∈ H.cells})
    (hPointers : ∀ u v, v ∈ pointers u ↔ H.graph.Adj u v)
    (roots : List {a // a ∈ H.cells})
    (hRoots : ∀ u, u ∈ roots ↔ u ∈ H.roots) (hRootNodup : roots.Nodup)
    (capacity : Nat)
    (hCapacity : (liveCells H).card + pointerCount H pointers ≤ capacity) (half : Bool) :
    ∃ k ≤ (liveCells H).card + 1, ∃ s,
      run capacity pointers roots half k = some s ∧
      s.scan = s.next ∧ s.finished = true ∧ s.activeHalf = !half ∧
      (∀ j ≤ k, ∀ t, run capacity pointers roots half j = some t → Invariant pointers t) ∧
      (∀ u, (∃ b, s.forward u = some b) ↔ H.Reachable u) ∧
      (s.allocations.map Prod.fst).Nodup ∧
      (∀ u b, (u, b) ∈ s.allocations ↔ s.forward u = some b) ∧
      (∃ e : {u : {a // a ∈ H.cells} // H.Reachable u} ≃ {b // b ∈ (heap s).cells},
        (∀ u, s.forward u.val = some (e u).val) ∧
        (∀ u v, H.graph.Adj u.val v.val ↔ (heap s).graph.Adj (e u) (e v)) ∧
        (∀ u, u.val ∈ H.roots ↔ e u ∈ (heap s).roots) ∧
        (∀ u v, Relation.ReflTransGen H.graph.Adj u.val v.val ↔
          Relation.ReflTransGen (heap s).graph.Adj (e u) (e v)) ∧
        (∀ u, s.memory (e u).val =
          ((pointers u.val).mapM s.forward).map (List.map Sum.inr))) ∧
      (∀ b, (heap s).Reachable b) ∧
      s.work = 1 + 5 * (liveCells H).card + 2 * roots.length + 3 * pointerCount H pointers ∧
      s.work ≤ 1 + 7 * (liveCells H).card + 3 * pointerCount H pointers ∧
      s.next = (liveCells H).card + pointerCount H pointers ∧ s.next ≤ capacity ∧
      (∀ b, (∃ fields, s.memory b = some fields) ↔ b ∈ (heap s).cells) ∧
      (∀ w, w < s.next ↔ ∃ u b, (u, b) ∈ s.allocations ∧
        b ≤ w ∧ w < b + 1 + (pointers u).length) ∧
      s.allocations.Pairwise (fun p q => p.2 + 1 + (pointers p.1).length ≤ q.2)

end Cslib.GarbageCollection.Copying
