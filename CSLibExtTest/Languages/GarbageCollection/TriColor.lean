/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.GarbageCollection.TriColor

/-!
# Tests for tri-color marking and collection runs

Concrete heaps check propagation paths, P1–P3, monotone darkening, a mutator redirection, an
appending step, the all-white initial condition, and the cooperation criteria CC1 and CC2.
-/

@[expose] public section

namespace Cslib.GarbageCollection.TriColorTests

open Cslib.IMP Relation

/-! ### Colors and invariants on a three-cell chain -/

private def chainCells : Finset Nat := {0, 1, 2}

private abbrev chainEdge (a b : Nat) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)

private def chainHeap : HeapGraph Nat :=
  ⟨chainCells, ⟨fun a b => chainEdge a.val b.val⟩, {a | a.val = 0}⟩

private theorem chain_pointsTo_iff (a b : Nat) : chainHeap.PointsTo a b ↔ chainEdge a b := by
  constructor
  · rintro ⟨_, _, h⟩
    exact h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by decide, by decide, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨by decide, by decide, Or.inr ⟨rfl, rfl⟩⟩

private theorem chain_isRoot_iff (a : Nat) : chainHeap.IsRoot a ↔ a = 0 := by
  constructor
  · rintro ⟨_, h⟩
    exact h
  · rintro rfl
    exact ⟨by decide, rfl⟩

private theorem chain_reachable_zero : chainHeap.ReachableAddr 0 :=
  HeapGraph.IsRoot.reachableAddr (chain_isRoot_iff 0 |>.mpr rfl)

private theorem chain_reachable_one : chainHeap.ReachableAddr 1 :=
  chain_reachable_zero.pointsTo ((chain_pointsTo_iff 0 1).mpr (Or.inl ⟨rfl, rfl⟩))

private theorem chain_reachable_two : chainHeap.ReachableAddr 2 :=
  chain_reachable_one.pointsTo ((chain_pointsTo_iff 1 2).mpr (Or.inr ⟨rfl, rfl⟩))

private def allWhiteState : TriColorState Nat where
  heap := chainHeap
  color := fun _ => .white
  free := ∅
  nil := 0
  lastMutatorEdge := none

private def propagationColor (a : Nat) : MarkColor :=
  if a = 0 then .gray else .white

private def propagationState : TriColorState Nat where
  heap := chainHeap
  color := propagationColor
  free := ∅
  nil := 0
  lastMutatorEdge := none

/-- The explicit initial marking is all white and contains no black cell. -/
example : AllWhite allWhiteState ∧ NoBlack allWhiteState := by
  constructor
  · intro a ha
    rfl
  · intro a ha
    simp [allWhiteState]

/-- Changing only the root from white to gray makes no allocated cell lighter. -/
example : MarkingMonotone allWhiteState propagationState := by
  refine ⟨⟨rfl, fun _ => Iff.rfl⟩, ?_⟩
  intro a ha
  change MarkColor.white ≤ (if a = 0 then MarkColor.gray else MarkColor.white)
  by_cases h0 : a = 0
  · have hcolor : (if a = 0 then MarkColor.gray else MarkColor.white) = .gray :=
      ite_eq_left h0
    rw [hcolor]
    decide
  · have hcolor : (if a = 0 then MarkColor.gray else MarkColor.white) = .white :=
      ite_eq_right h0
    rw [hcolor]

/-- The chain from gray `0` through white `1` to white `2` is a propagation path. -/
example : PropagationPath propagationState 2 := by
  refine ⟨0, by simp [propagationState, propagationColor], ?_⟩
  exact (TransGen.single
    ⟨(chain_pointsTo_iff 0 1).mpr (Or.inl ⟨rfl, rfl⟩), by simp [propagationState,
      propagationColor]⟩).tail
    ⟨(chain_pointsTo_iff 1 2).mpr (Or.inr ⟨rfl, rfl⟩), by simp [propagationState,
      propagationColor]⟩

private theorem chain_strong : StrongTricolorInvariant propagationState := by
  intro u v huv hu
  by_cases h0 : u = 0 <;> simp [propagationState, propagationColor, h0] at hu

private theorem chain_roots_not_white :
    ∀ r, propagationState.heap.IsRoot r → propagationState.color r ≠ .white := by
  intro r hr
  have hr0 : r = 0 := (chain_isRoot_iff r).mp hr
  simp [propagationState, propagationColor, hr0]

/-- On the chain, P2 follows from P1 and the nonwhite root. -/
example : PropagationInvariant propagationState :=
  chain_strong.propagationInvariant chain_roots_not_white

private def lastEdgeColor (a : Nat) : MarkColor :=
  if a = 0 then .black else .white

private def lastEdgeState : TriColorState Nat where
  heap := chainHeap
  color := lastEdgeColor
  free := ∅
  nil := 0
  lastMutatorEdge := some (0, 1)

/-- The only black-to-white edge is the edge recorded by the last mutator redirection. -/
example : LastEdgeInvariant lastEdgeState := by
  intro u v huv hu hv
  have hu0 : u = 0 := by
    simpa [lastEdgeState, lastEdgeColor] using hu
  have huv' := (chain_pointsTo_iff u v).mp huv
  rcases huv' with h | h
  · simp [lastEdgeState, hu0, h.2]
  · exact (Nat.zero_ne_one (hu0.symm.trans h.1)).elim

/-- Without a recorded mutator edge, the black-to-white edge `0 → 1` violates P3. -/
example : ¬LastEdgeInvariant { lastEdgeState with lastMutatorEdge := none } := by
  intro h
  have hblack : ({ lastEdgeState with lastMutatorEdge := none }).color 0 = .black := by
    simp [lastEdgeState, lastEdgeColor]
  have hwhite : ({ lastEdgeState with lastMutatorEdge := none }).color 1 = .white := by
    simp [lastEdgeState, lastEdgeColor]
  simpa [lastEdgeState] using
    (h ((chain_pointsTo_iff 0 1).mpr (Or.inl ⟨rfl, rfl⟩)) hblack hwhite)

/-! ### A mutator redirection -/

private abbrev redirectedEdge (a b : Nat) : Prop :=
  (a = 0 ∧ b = 2) ∨ (chainEdge a b ∧ ¬(a = 0 ∧ b = 1))

private def redirectedHeap : HeapGraph Nat :=
  ⟨chainCells, ⟨fun a b => redirectedEdge a.val b.val⟩, {a | a.val = 0}⟩

private theorem redirected_pointsTo_iff (a b : Nat) :
    redirectedHeap.PointsTo a b ↔ redirectedEdge a b := by
  constructor
  · rintro ⟨_, _, h⟩
    exact h
  · intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨h, hn⟩
    · exact ⟨by decide, by decide, Or.inl ⟨rfl, rfl⟩⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hn ⟨rfl, rfl⟩).elim
      · exact ⟨by decide, by decide, Or.inr ⟨Or.inr ⟨rfl, rfl⟩, by simp⟩⟩

private def redirectedState : TriColorState Nat where
  heap := redirectedHeap
  color := fun _ => .white
  free := ∅
  nil := 0
  lastMutatorEdge := some (0, 2)

/-- The mutator can redirect `0 → 1` to the already reachable target `2`. -/
example : MutatorStep allWhiteState redirectedState 0 1 2 := by
  refine ⟨⟨chain_reachable_zero, chain_reachable_two,
    (chain_pointsTo_iff 0 1).mpr (Or.inl ⟨rfl, rfl⟩),
    ⟨rfl, fun _ => Iff.rfl⟩, ?_⟩, rfl, rfl, rfl⟩
  intro a b
  change redirectedHeap.PointsTo a b ↔
    (a = 0 ∧ b = 2) ∨ (chainHeap.PointsTo a b ∧ ¬(a = 0 ∧ b = 1))
  rw [redirected_pointsTo_iff, chain_pointsTo_iff]

/-! ### Appending a garbage node -/

private def appendCells : Finset Nat := {0, 1}

private def appendBeforeHeap : HeapGraph Nat :=
  ⟨appendCells, ⟨fun _ _ => False⟩, {a | a.val = 0}⟩

private abbrev appendAfterEdge (a b : Nat) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)

private def appendAfterHeap : HeapGraph Nat :=
  ⟨appendCells, ⟨fun a b => appendAfterEdge a.val b.val⟩, {a | a.val = 0}⟩

private theorem appendBefore_pointsTo_iff (a b : Nat) :
    appendBeforeHeap.PointsTo a b ↔ False := by
  constructor
  · rintro ⟨_, _, h⟩
    exact h
  · intro h
    exact h.elim

private theorem appendAfter_pointsTo_iff (a b : Nat) :
    appendAfterHeap.PointsTo a b ↔ appendAfterEdge a b := by
  constructor
  · rintro ⟨_, _, h⟩
    exact h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by decide, by decide, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨by decide, by decide, Or.inr ⟨rfl, rfl⟩⟩

private theorem appendBefore_isRoot_iff (a : Nat) : appendBeforeHeap.IsRoot a ↔ a = 0 := by
  constructor
  · rintro ⟨_, h⟩
    exact h
  · rintro rfl
    exact ⟨by decide, rfl⟩

private theorem appendAfter_isRoot_iff (a : Nat) : appendAfterHeap.IsRoot a ↔ a = 0 := by
  constructor
  · rintro ⟨_, h⟩
    exact h
  · rintro rfl
    exact ⟨by decide, rfl⟩

private theorem appendBefore_reachable_zero : appendBeforeHeap.ReachableAddr 0 :=
  HeapGraph.IsRoot.reachableAddr (appendBefore_isRoot_iff 0 |>.mpr rfl)

private theorem appendBefore_not_reachable_one : ¬appendBeforeHeap.ReachableAddr 1 := by
  rw [HeapGraph.reachableAddr_iff_reflTransGen]
  rintro ⟨r, hr, path⟩
  have hr0 : r = 0 := (appendBefore_isRoot_iff r).mp hr
  subst r
  cases path with
  | tail _ edge => exact (appendBefore_pointsTo_iff _ _).mp edge

private theorem appendAfter_reachable_zero : appendAfterHeap.ReachableAddr 0 :=
  HeapGraph.IsRoot.reachableAddr (appendAfter_isRoot_iff 0 |>.mpr rfl)

private theorem appendAfter_reachable_one : appendAfterHeap.ReachableAddr 1 :=
  appendAfter_reachable_zero.pointsTo
    ((appendAfter_pointsTo_iff 0 1).mpr (Or.inl ⟨rfl, rfl⟩))

private def appendBefore : TriColorState Nat where
  heap := appendBeforeHeap
  color := fun _ => .white
  free := ∅
  nil := 0
  lastMutatorEdge := none

private def appendAfter : TriColorState Nat where
  heap := appendAfterHeap
  color := fun _ => .white
  free := Set.insert 1 ∅
  nil := 0
  lastMutatorEdge := none

private theorem append_one : AppendStep appendBefore appendAfter 1 := by
  refine ⟨by decide, rfl, ⟨rfl, fun _ => Iff.rfl⟩, rfl, rfl, rfl, rfl,
    appendAfter_reachable_one, ?_⟩
  intro b hb
  rcases (appendAfter_pointsTo_iff 1 b).mp hb with h | h
  · exact (Nat.one_ne_zero h.1).elim
  · exact Or.inl h.2

/-- Appending the white garbage node `1` adds it to the free list, makes it reachable from the free
root, and leaves only its edge to NIL. -/
example : AppendStep appendBefore appendAfter 1 := append_one

/-- Free-list membership in the appended state is reachable from a root. -/
example : FreeListReachable appendAfter := by
  intro a ha
  have ha1 : a = 1 := by
    change a = 1 ∨ a ∈ (∅ : Set Nat) at ha
    exact ha.resolve_right (Set.notMem_empty a)
  subst a
  exact appendAfter_reachable_one

/-! ### A run satisfying CC1 and CC2 -/

private def markedAfter : TriColorState Nat :=
  { appendAfter with color := fun a => if a = 0 ∨ a = 1 then .black else .white }

private def runState : Nat → TriColorState Nat
  | 0 => appendBefore
  | 1 => appendAfter
  | 2 => markedAfter
  | _ => appendAfter

private def runPhase : Nat → CollectorPhase
  | 0 => .appending
  | 1 => .marking
  | 2 => .appending
  | _ => .marking

private def runAction : Nat → CollectionAction Nat
  | 0 => .collectorAppend 1
  | _ => .collectorStep

private theorem collector_holds (before after : TriColorState Nat)
    (hheap : before.heap = after.heap) (hnil : after.nil = before.nil)
    (hlast : after.lastMutatorEdge = before.lastMutatorEdge) :
    CollectionAction.Holds .collectorStep before after := by
  refine ⟨⟨congrArg HeapGraph.cells hheap, ?_⟩, hnil, hlast⟩
  intro a
  rw [hheap]

private def run : CollectionRun Nat where
  state := runState
  phase := runPhase
  action := runAction
  step_holds := by
    intro n
    match n with
    | 0 => exact append_one
    | 1 => exact collector_holds _ _ rfl rfl rfl
    | 2 => exact collector_holds _ _ rfl rfl rfl
    | _ + 3 => exact collector_holds _ _ rfl rfl rfl
  append_during_phase := by
    intro n node h
    match n with
    | 0 => rfl
    | 1 => simp [runAction] at h
    | 2 => simp [runAction] at h
    | _ + 3 => simp [runAction] at h

private theorem first_append_end_zero : FirstAppendingEnd run 0 0 := by
  refine ⟨by omega, by simp [EndsAppending, run, runPhase], ?_⟩
  intro k hk hk'
  omega

private theorem first_append_end_two : FirstAppendingEnd run 1 2 := by
  refine ⟨by omega, by simp [EndsAppending, run, runPhase], ?_⟩
  intro k hk hk'
  have hk1 : k = 1 := by omega
  subst k
  simp [EndsAppending, run, runPhase]

/-- The fixture starts all white. -/
example : StartsAllWhite run := by
  intro a ha
  rfl

/-- The garbage node present at the first appending phase is appended immediately, hence before the
end of the next appending phase. Later appending starts contain no garbage. -/
example : CC1 run := by
  intro n a hbegin ha hgarbage
  match n with
  | 0 =>
      have ha01 : a = 0 ∨ a = 1 := by
        change a ∈ appendCells at ha
        simpa [appendCells] using ha
      rcases ha01 with rfl | rfl
      · exact (hgarbage appendBefore_reachable_zero).elim
      · exact ⟨0, 2, first_append_end_zero, first_append_end_two,
          0, by omega, by omega, rfl⟩
  | 1 => simp [BeginsAppending, run, runPhase] at hbegin
  | 2 =>
      have ha01 : a = 0 ∨ a = 1 := by
        change a ∈ appendCells at ha
        simpa [appendCells] using ha
      rcases ha01 with rfl | rfl
      · exact (hgarbage appendAfter_reachable_zero).elim
      · exact (hgarbage appendAfter_reachable_one).elim
  | _ + 3 => simp [BeginsAppending, run, runPhase] at hbegin

/-- The only collector graph change is the append of garbage node `1`; all later collector steps
preserve the heap shape and free-list membership. -/
example : CC2 run := by
  intro n
  match n with
  | 0 => exact appendBefore_not_reachable_one
  | 1 => exact ⟨fun _ _ => Iff.rfl, rfl⟩
  | 2 => exact ⟨fun _ _ => Iff.rfl, rfl⟩
  | _ + 3 => exact ⟨fun _ _ => Iff.rfl, rfl⟩

end Cslib.GarbageCollection.TriColorTests
