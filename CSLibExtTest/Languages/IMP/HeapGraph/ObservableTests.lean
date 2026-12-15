/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.IMP.HeapGraph.Observable
import Mathlib.Data.Finset.Basic

/-!
# Tests for the observable heap and observational equivalence

The fixture heap has the cells `0, 1, 2, 3, 4`, the root `0`, a reachable cycle `0 → 1 → 2 → 0`
and an unreachable cycle `3 → 4 → 3`. The checks cover reachable and unreachable addresses, the
observable heap, observational equivalence with a heap that drops the garbage (`pruned`) and with
one whose garbage points into the reachable part (`rewired`), two heaps that are not equivalent to
the fixture (`cut`, `twoRoots`), and heaps without roots. Statement pins restate every theorem of
the observable-heap module and are closed by applying it.
-/

namespace Cslib.IMP.HeapGraph.ObservableTests

open Relation

/-- A heap over `Nat` with the given allocated addresses, pointer relation and root predicate. -/
private def mkHeap (cells : Finset Nat) (edge : Nat → Nat → Prop) (root : Nat → Prop) :
    HeapGraph Nat where
  cells := cells
  graph := ⟨fun u v => edge u.1 v.1⟩
  roots := {v | root v.1}

private theorem pointsTo_mkHeap {cells : Finset Nat} {edge : Nat → Nat → Prop}
    {root : Nat → Prop} {a b : Nat} :
    (mkHeap cells edge root).PointsTo a b ↔ a ∈ cells ∧ b ∈ cells ∧ edge a b :=
  ⟨fun ⟨ha, hb, h⟩ => ⟨ha, hb, h⟩, fun ⟨ha, hb, h⟩ => ⟨ha, hb, h⟩⟩

private theorem isRoot_mkHeap {cells : Finset Nat} {edge : Nat → Nat → Prop}
    {root : Nat → Prop} {a : Nat} :
    (mkHeap cells edge root).IsRoot a ↔ a ∈ cells ∧ root a :=
  ⟨fun ⟨ha, h⟩ => ⟨ha, h⟩, fun ⟨ha, h⟩ => ⟨ha, h⟩⟩

/-- The pointers of the reachable cycle `0 → 1 → 2 → 0`. -/
private def liveEdge (a b : Nat) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0)

/-- The fixture's pointers: the reachable cycle and the garbage cycle `3 → 4 → 3`. -/
private def fixtureEdge (a b : Nat) : Prop :=
  liveEdge a b ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3)

private def fixture : HeapGraph Nat := mkHeap {0, 1, 2, 3, 4} fixtureEdge (· = 0)

/-! ### Reachable and unreachable addresses -/

private theorem fixture_reach_0 : fixture.ReachableAddr 0 :=
  IsRoot.reachableAddr (isRoot_mkHeap.mpr ⟨by decide, rfl⟩)

private theorem fixture_reach_1 : fixture.ReachableAddr 1 :=
  fixture_reach_0.pointsTo (pointsTo_mkHeap.mpr ⟨by decide, by decide, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩)

private theorem fixture_reach_2 : fixture.ReachableAddr 2 :=
  fixture_reach_1.pointsTo
    (pointsTo_mkHeap.mpr ⟨by decide, by decide, Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)

/-- Every reachable address of the fixture lies on the reachable cycle: the set `{0, 1, 2}`
contains the root and is closed under the fixture's pointers. -/
private theorem fixture_live {a : Nat} (h : fixture.ReachableAddr a) : a = 0 ∨ a = 1 ∨ a = 2 := by
  obtain ⟨r, hr, hpath⟩ := reachableAddr_iff_reflTransGen.mp h
  obtain rfl : r = 0 := (isRoot_mkHeap.mp hr).2
  clear h hr
  induction hpath with
  | refl => exact Or.inl rfl
  | tail _ hstep ih =>
      obtain ⟨-, -, hedge⟩ := pointsTo_mkHeap.mp hstep
      rcases hedge with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- The garbage cells are not reachable. -/
example : ¬ fixture.ReachableAddr 3 := fun h => by have := fixture_live h; omega

example : ¬ fixture.ReachableAddr 4 := fun h => by have := fixture_live h; omega

/-- Reachability as a closure from a root, on a two-step path. -/
example : fixture.ReachableAddr 2 :=
  reachableAddr_iff_reflTransGen.mpr ⟨0, isRoot_mkHeap.mpr ⟨by decide, rfl⟩,
    ReflTransGen.tail
      (ReflTransGen.single (pointsTo_mkHeap.mpr ⟨by decide, by decide, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩))
      (pointsTo_mkHeap.mpr ⟨by decide, by decide, Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)⟩

/-! ### The observable heap -/

private theorem fixture_reachableCells : fixture.reachableCells = {0, 1, 2} := by
  ext a
  rw [mem_reachableCells]
  constructor
  · intro h
    rcases fixture_live h with rfl | rfl | rfl <;> decide
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    exacts [fixture_reach_0, fixture_reach_1, fixture_reach_2]

/-- The observable heap keeps exactly the reachable cells. -/
example : fixture.observable.cells = {0, 1, 2} := fixture_reachableCells

/-- The observable heap of the fixture is not the fixture: the garbage cells are dropped. -/
example : fixture.observable ≠ fixture := by
  intro h
  have hcells : fixture.observable.cells = fixture.cells := congrArg HeapGraph.cells h
  have h3 : (3 : Nat) ∈ fixture.cells := by decide
  rw [← hcells] at h3
  exact absurd h3 (by rw [show fixture.observable.cells = {0, 1, 2} from fixture_reachableCells]; decide)

/-- Pointers of the observable heap: only those out of reachable addresses remain. -/
example : ¬ fixture.observable.PointsTo 3 4 := by
  rw [pointsTo_observable_iff]
  exact fun ⟨h, _⟩ => by have := fixture_live h; omega

/-! ### Observational equivalence -/

/-- The fixture with its garbage cells removed. -/
private def pruned : HeapGraph Nat := mkHeap {0, 1, 2} liveEdge (· = 0)

/-- The fixture with the garbage pointer `3 → 4` redirected into the reachable part, `3 → 0`. -/
private def rewired : HeapGraph Nat :=
  mkHeap {0, 1, 2, 3, 4} (fun a b => liveEdge a b ∨ (a = 3 ∧ b = 0) ∨ (a = 4 ∧ b = 3)) (· = 0)

/-- The fixture without the pointer `1 → 2`, which makes cell `2` unreachable. -/
private def cut : HeapGraph Nat :=
  mkHeap {0, 1, 2, 3, 4}
    (fun a b => (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 0) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3)) (· = 0)

/-- The fixture with the garbage cell `3` as a second root. -/
private def twoRoots : HeapGraph Nat := mkHeap {0, 1, 2, 3, 4} fixtureEdge (fun a => a = 0 ∨ a = 3)

private theorem fixture_obsEquiv_pruned : fixture.ObsEquiv pruned := by
  refine ⟨fun a => ?_, fun a b ha => ?_⟩
  · simp only [fixture, pruned, isRoot_mkHeap, Finset.mem_insert, Finset.mem_singleton]
    omega
  · simp only [fixture, pruned, pointsTo_mkHeap, fixtureEdge, liveEdge, Finset.mem_insert,
      Finset.mem_singleton]
    have := fixture_live ha
    omega

private theorem fixture_obsEquiv_rewired : fixture.ObsEquiv rewired := by
  refine ⟨fun a => ?_, fun a b ha => ?_⟩
  · simp only [fixture, rewired, isRoot_mkHeap]
  · simp only [fixture, rewired, pointsTo_mkHeap, fixtureEdge, liveEdge, Finset.mem_insert,
      Finset.mem_singleton]
    have := fixture_live ha
    omega

/-- Removing garbage keeps the heap equivalent, although the two heaps differ. -/
example : pruned ≠ fixture := by
  intro h
  have h3 : (3 : Nat) ∈ fixture.cells := by decide
  rw [← h] at h3
  exact absurd h3 (by decide)

/-- Equivalent heaps have equal observable heaps. -/
example : fixture.observable = pruned.observable :=
  obsEquiv_iff_observable_eq.mp fixture_obsEquiv_pruned

/-- A garbage pointer into the reachable part changes nothing observable. -/
example : fixture.observable = rewired.observable :=
  obsEquiv_iff_observable_eq.mp fixture_obsEquiv_rewired

/-- The redirected garbage cell stays unreachable. -/
example : ¬ rewired.ReachableAddr 3 := fun h => by
  have := fixture_live (fixture_obsEquiv_rewired.reachableAddr_iff.mpr h)
  omega

/-- Cutting a reachable pointer is observable. -/
example : ¬ fixture.ObsEquiv cut := fun h => by
  have h12 : fixture.PointsTo 1 2 :=
    pointsTo_mkHeap.mpr ⟨by decide, by decide, Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have := pointsTo_mkHeap.mp ((h.2 1 2 fixture_reach_1).mp h12)
  omega

/-- An extra root is observable, even on a garbage cell. -/
example : ¬ fixture.ObsEquiv twoRoots := fun h => by
  have h3 : twoRoots.IsRoot 3 := isRoot_mkHeap.mpr ⟨by decide, Or.inr rfl⟩
  have := isRoot_mkHeap.mp ((h.1 3).mpr h3)
  omega

/-- Observational equivalence is symmetric. -/
example : pruned.ObsEquiv fixture := obsEquiv_equivalence.symm fixture_obsEquiv_pruned

/-- Every heap is equivalent to its observable heap. -/
example : fixture.ObsEquiv fixture.observable := obsEquiv_observable fixture

/-! ### Heaps without roots, and heaps whose cells are all reachable -/

/-- The fixture without roots. -/
private def rootless : HeapGraph Nat where
  cells := {0, 1, 2, 3, 4}
  graph := ⟨fun u v => fixtureEdge u.1 v.1⟩
  roots := ∅

/-- The heap with no cells. -/
private def emptyHeap : HeapGraph Nat where
  cells := ∅
  graph := ⊥
  roots := ∅

example (v : {a // a ∈ rootless.cells}) : ¬ rootless.Reachable v :=
  not_reachable_of_roots_eq_empty rfl v

example : rootless.observable.cells = ∅ := observable_cells_eq_empty_of_roots_eq_empty rfl

example : rootless.ObsEquiv emptyHeap := obsEquiv_of_roots_eq_empty rfl rfl

/-- Every cell of `pruned` is reachable, so `pruned` is its own observable heap. -/
example : pruned.observable = pruned := by
  have h0 : pruned.ReachableAddr 0 := IsRoot.reachableAddr (isRoot_mkHeap.mpr ⟨by decide, rfl⟩)
  have h1 : pruned.ReachableAddr 1 :=
    h0.pointsTo (pointsTo_mkHeap.mpr ⟨by decide, by decide, Or.inl ⟨rfl, rfl⟩⟩)
  have h2 : pruned.ReachableAddr 2 :=
    h1.pointsTo (pointsTo_mkHeap.mpr ⟨by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
  refine observable_eq_self_iff.mpr fun ⟨a, ha⟩ => ?_
  have hmem : a = 0 ∨ a = 1 ∨ a = 2 := by
    simpa only [pruned, mkHeap, Finset.mem_insert, Finset.mem_singleton] using ha
  rcases hmem with rfl | rfl | rfl
  · exact h0.2
  · exact h1.2
  · exact h2.2

/-- The heap with no cells is its own observable heap. -/
example : emptyHeap.observable = emptyHeap :=
  observable_eq_self_iff.mpr fun v => absurd v.2 (Finset.notMem_empty v.1)

/-! ### Statement pins -/

section Pins

universe u

variable {Addr : Type u}

theorem reachableAddr_iff_reflTransGen_pin {H : HeapGraph Addr} {a : Addr} :
    H.ReachableAddr a ↔ ∃ r, H.IsRoot r ∧ ReflTransGen H.PointsTo r a :=
  reachableAddr_iff_reflTransGen

theorem ReachableAddr.mem_cells_pin {H : HeapGraph Addr} {a : Addr} (h : H.ReachableAddr a) :
    a ∈ H.cells :=
  h.mem_cells

theorem IsRoot.reachableAddr_pin {H : HeapGraph Addr} {a : Addr} (h : H.IsRoot a) :
    H.ReachableAddr a :=
  h.reachableAddr

theorem ReachableAddr.pointsTo_pin {H : HeapGraph Addr} {a b : Addr} (ha : H.ReachableAddr a)
    (hab : H.PointsTo a b) : H.ReachableAddr b :=
  ha.pointsTo hab

theorem mem_reachableCells_pin {H : HeapGraph Addr} {a : Addr} :
    a ∈ H.reachableCells ↔ H.ReachableAddr a :=
  mem_reachableCells

theorem ext_addr_pin {H H' : HeapGraph Addr} (hcells : H.cells = H'.cells)
    (hpoints : ∀ a b, H.PointsTo a b ↔ H'.PointsTo a b)
    (hroots : ∀ a, H.IsRoot a ↔ H'.IsRoot a) : H = H' :=
  ext_addr hcells hpoints hroots

theorem reachableAddr_observable_iff_pin {H : HeapGraph Addr} {a : Addr} :
    H.observable.ReachableAddr a ↔ H.ReachableAddr a :=
  reachableAddr_observable_iff

theorem pointsTo_observable_iff_pin {H : HeapGraph Addr} {a b : Addr} :
    H.observable.PointsTo a b ↔ H.ReachableAddr a ∧ H.PointsTo a b :=
  pointsTo_observable_iff

theorem isRoot_observable_iff_pin {H : HeapGraph Addr} {a : Addr} :
    H.observable.IsRoot a ↔ H.IsRoot a :=
  isRoot_observable_iff

theorem observable_observable_pin (H : HeapGraph Addr) :
    H.observable.observable = H.observable :=
  observable_observable H

theorem ObsEquiv.reachableAddr_iff_pin {H H' : HeapGraph Addr} (h : H.ObsEquiv H') {a : Addr} :
    H.ReachableAddr a ↔ H'.ReachableAddr a :=
  h.reachableAddr_iff

theorem obsEquiv_equivalence_pin : Equivalence (@ObsEquiv Addr) :=
  obsEquiv_equivalence

theorem obsEquiv_observable_pin (H : HeapGraph Addr) : H.ObsEquiv H.observable :=
  obsEquiv_observable H

theorem obsEquiv_iff_observable_eq_pin {H H' : HeapGraph Addr} :
    H.ObsEquiv H' ↔ H.observable = H'.observable :=
  obsEquiv_iff_observable_eq

theorem not_reachable_of_roots_eq_empty_pin {H : HeapGraph Addr} (h : H.roots = ∅)
    (v : {a // a ∈ H.cells}) : ¬ H.Reachable v :=
  not_reachable_of_roots_eq_empty h v

theorem observable_cells_eq_empty_of_roots_eq_empty_pin {H : HeapGraph Addr} (h : H.roots = ∅) :
    H.observable.cells = ∅ :=
  observable_cells_eq_empty_of_roots_eq_empty h

theorem obsEquiv_of_roots_eq_empty_pin {H H' : HeapGraph Addr} (h : H.roots = ∅)
    (h' : H'.roots = ∅) : H.ObsEquiv H' :=
  obsEquiv_of_roots_eq_empty h h'

theorem observable_eq_self_iff_pin {H : HeapGraph Addr} :
    H.observable = H ↔ ∀ v : {a // a ∈ H.cells}, H.Reachable v :=
  observable_eq_self_iff

end Pins

end Cslib.IMP.HeapGraph.ObservableTests
