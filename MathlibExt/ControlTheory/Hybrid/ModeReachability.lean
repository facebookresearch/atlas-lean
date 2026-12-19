/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ControlTheory.Hybrid.ClosedInvariantExecution

/-!
# Reachability in the mode graph of a hybrid automaton

Ignoring continuous coordinates gives a graph on locations. Finite executions project to
paths in this graph: time transitions leave the location unchanged, and jumps follow edges.
If every named edge can jump from every coordinate at its source, paths in the mode graph
also lift to finite executions. No corresponding claim is made for a prescribed final coordinate.
-/

@[expose] public section

namespace ControlTheory.Hybrid.ClosedInvariantAutomaton

variable {L E : Type*} {n : ℕ} [Finite L] [Finite E]
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "State" => (L × EuclideanSpace ℝ (Fin n))

/-- The mode graph remembers only the endpoints of each named edge. -/
def ModeStep (H : ClosedInvariantAutomaton L E n) (l k : L) : Prop :=
  ∃ e, H.source e = l ∧ H.target e = k

/-- A mode is graph-reachable if some initial state's location starts a mode path to it. -/
def ModeReachable (H : ClosedInvariantAutomaton L E n) (l : L) : Prop :=
  ∃ s ∈ H.initial, Relation.ReflTransGen H.ModeStep s.1 l

variable {H : ClosedInvariantAutomaton L E n}

private theorem jump_modeStep {e : E} {s t : State} (h : H.JumpStep e s t) :
    H.ModeStep s.1 t.1 := by
  cases h
  exact ⟨e, rfl, rfl⟩

/-- A finite execution projects to a mode path, dropping the time steps. -/
theorem executes_modePath {s t : State} (h : H.Executes s t) :
    Relation.ReflTransGen H.ModeStep s.1 t.1 := by
  have path := (H.executes_iff_timedPath s t).mp h
  clear h
  induction path with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨_, label⟩ := step
    cases label with
    | time ht => exact ht.location_eq ▸ ih
    | jump hj => exact ih.tail (jump_modeStep hj)

/-- A reachable state can only occur in a graph-reachable mode. -/
theorem Reachable.modeReachable {t : State} (h : H.Reachable t) : H.ModeReachable t.1 := by
  obtain ⟨s, hs, path⟩ := (H.reachable_iff_timedPath t).mp h
  exact ⟨s, hs, executes_modePath ((H.executes_iff_timedPath s t).mpr path)⟩

private theorem liftModePath
    (canJump : ∀ (e : E) (x : Point),
      ∃ y, H.JumpStep e (H.source e, x) (H.target e, y))
    {l k : L} (path : Relation.ReflTransGen H.ModeStep l k) (x : Point) :
    ∃ y : Point, Relation.ReflTransGen (fun a b => ∃ label, H.Transition label a b)
      (l, x) (k, y) := by
  induction path with
  | refl => exact ⟨x, .refl⟩
  | tail _ hstep ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨e, hsrc, htgt⟩ := hstep
    obtain ⟨z, hj⟩ := canJump e y
    rw [hsrc, htgt] at hj
    exact ⟨z, hy.tail ⟨.inr e, .jump hj⟩⟩

/-- If every named edge can jump from every source coordinate, mode-graph reachability is
exact: it means that some continuous coordinate in that mode is reachable. -/
theorem modeReachable_iff_exists_reachable (k : L)
    (canJump : ∀ (e : E) (x : Point),
      ∃ y, H.JumpStep e (H.source e, x) (H.target e, y)) :
    H.ModeReachable k ↔ ∃ y : Point, H.Reachable (k, y) := by
  constructor
  · rintro ⟨⟨l, x⟩, hs, path⟩
    obtain ⟨y, hy⟩ := liftModePath canJump path x
    exact ⟨y, (H.reachable_iff_timedPath (k, y)).mpr ⟨(l, x), hs, hy⟩⟩
  · rintro ⟨y, hy⟩
    exact hy.modeReachable

end ControlTheory.Hybrid.ClosedInvariantAutomaton
