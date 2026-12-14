/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ControlTheory.Hybrid.ClosedInvariantExecution

/-!
# Relaxing the constraints of a hybrid automaton

Enlarging the initial sets, invariants, permitted velocities, guards, and resets without
changing the endpoints of named edges preserves the original timed transitions. In particular,
a finite trajectory of the original automaton remains possible in the relaxed one. The
relaxed automaton may have additional executions.
-/

@[expose] public section

namespace ControlTheory.Hybrid.ClosedInvariantAutomaton

open Set
open scoped NNReal

variable {L E : Type*} {n : ℕ} [Finite L] [Finite E]
local notation "State" => (L × EuclideanSpace ℝ (Fin n))

/-- `K` relaxes `H` if constraints can only grow and the edge endpoints stay fixed. -/
structure IsExecutionRelaxation (H K : ClosedInvariantAutomaton L E n) : Prop where
  /-- Every original initial state is an initial state of the relaxation. -/
  initial_subset : H.initial ⊆ K.initial
  /-- Every original invariant is contained in the corresponding relaxed invariant. -/
  invariant_subset : ∀ l, H.invariant l ⊆ K.invariant l
  /-- Every originally permitted velocity is still permitted. -/
  flow_subset : ∀ l x, H.flow l x ⊆ K.flow l x
  /-- Each named edge retains its source location. -/
  source_eq : ∀ e, H.source e = K.source e
  /-- Each named edge retains its target location. -/
  target_eq : ∀ e, H.target e = K.target e
  /-- Every originally enabled coordinate still enables the same edge. -/
  guard_subset : ∀ e, H.guard e ⊆ K.guard e
  /-- Every originally permitted reset is still permitted. -/
  reset_subset : ∀ e x, H.reset e x ⊆ K.reset e x

namespace IsExecutionRelaxation

variable {H K : ClosedInvariantAutomaton L E n}

/-- The same arcs and their concatenations witness the time step in the relaxation. -/
theorem timeStep (h : IsExecutionRelaxation H K) {r : ℝ≥0} {s t : State}
    (hs : H.TimeStep r s t) : K.TimeStep r s t := by
  induction hs with
  | stay s hm => exact .stay s (h.invariant_subset _ hm)
  | segment l d hd x hc hm hf =>
    refine .segment l d hd x hc (fun τ hτ => h.invariant_subset l (hm τ hτ)) ?_
    intro τ hτ
    obtain ⟨v, hv, hderiv⟩ := hf τ hτ
    exact ⟨v, h.flow_subset l (x τ) hv, hderiv⟩
  | append _ _ ih₁ ih₂ => exact .append ih₁ ih₂

/-- A jump is still enabled with the same edge identifier and the same reset endpoints. -/
theorem jumpStep (h : IsExecutionRelaxation H K) {e : E} {s t : State}
    (hs : H.JumpStep e s t) : K.JumpStep e s t := by
  cases hs with
  | step x y hg hr hm =>
    have hm' : y ∈ K.invariant (K.target e) := by
      rw [← h.target_eq e]
      exact h.invariant_subset _ hm
    rw [h.source_eq e, h.target_eq e]
    exact .step x y (h.guard_subset e hg) (h.reset_subset e x hr) hm'

/-- Every timed transition is preserved with its label unchanged. -/
theorem transition (h : IsExecutionRelaxation H K) {label : ℝ≥0 ⊕ E} {s t : State}
    (hs : H.Transition label s t) : K.Transition label s t := by
  cases hs with
  | time ht => exact .time (h.timeStep ht)
  | jump hj => exact .jump (h.jumpStep hj)

private theorem timedPath (h : IsExecutionRelaxation H K) {s t : State}
    (path : Relation.ReflTransGen (fun a b => ∃ label, H.Transition label a b) s t) :
    Relation.ReflTransGen (fun a b => ∃ label, K.Transition label a b) s t := by
  induction path with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨label, hstep⟩ := hstep
    exact ih.tail ⟨label, h.transition hstep⟩

/-- Relaxation preserves finite executions between any two states. -/
theorem executes (h : IsExecutionRelaxation H K) {s t : State}
    (hs : H.Executes s t) : K.Executes s t :=
  (K.executes_iff_timedPath s t).mpr (h.timedPath ((H.executes_iff_timedPath s t).mp hs))

/-- Reachability from the original initial set implies reachability in the relaxation. -/
theorem reachable (h : IsExecutionRelaxation H K) {t : State} (ht : H.Reachable t) :
    K.Reachable t := by
  obtain ⟨s, hs, path⟩ := (H.reachable_iff_timedPath t).mp ht
  exact (K.reachable_iff_timedPath t).mpr ⟨s, h.initial_subset hs, h.timedPath path⟩

end IsExecutionRelaxation

end ControlTheory.Hybrid.ClosedInvariantAutomaton
