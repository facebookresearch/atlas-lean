/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ControlTheory.Hybrid.ClosedInvariantExecution

/-!
# Labelled traces of finite hybrid executions

Record the ordered duration and jump labels of a finite path, without recording the internal
flow segment decomposition of a time step. Trace concatenation has matching endpoints, and
forgetting the labels gives the existing finite execution relation. Duration and jump-word
accounting respect concatenation.
-/

@[expose] public section

namespace ControlTheory.Hybrid.ClosedInvariantAutomaton

open scoped NNReal

/-- Total elapsed duration of the recorded time steps; jumps contribute zero. -/
noncomputable def traceDuration {E : Type*} (labels : List (ℝ≥0 ⊕ E)) : ℝ≥0 :=
  (labels.map (Sum.elim id fun _ => 0)).sum

/-- The jump identifiers in their original trace order, with all time labels removed. -/
def traceJumpEdges {E : Type*} (labels : List (ℝ≥0 ⊕ E)) : List E :=
  labels.filterMap (Sum.elim (fun _ => none) some)

/-- Combining traces adds the elapsed durations. -/
theorem traceDuration_append {E : Type*} (xs ys : List (ℝ≥0 ⊕ E)) :
    traceDuration (xs ++ ys) = traceDuration xs + traceDuration ys := by
  simp only [traceDuration, List.map_append, List.sum_append]

/-- Combining traces concatenates their jump words. -/
theorem traceJumpEdges_append {E : Type*} (xs ys : List (ℝ≥0 ⊕ E)) :
    traceJumpEdges (xs ++ ys) = traceJumpEdges xs ++ traceJumpEdges ys := by
  simp only [traceJumpEdges, List.filterMap_append]

variable {L E : Type*} {n : ℕ} [Finite L] [Finite E]
local notation "State" => (L × EuclideanSpace ℝ (Fin n))

/-- A finite path retaining the label of each transition, in chronological order. The empty
trace has no transition and does not assert that a zero-duration time step is enabled. -/
inductive ExecutionTrace (H : ClosedInvariantAutomaton L E n) :
    List (ℝ≥0 ⊕ E) → State → State → Prop where
  /-- The empty trace stays at its initial state. -/
  | nil (s : State) : ExecutionTrace H [] s s
  /-- Prepend one labelled transition to a trace. -/
  | cons {label : ℝ≥0 ⊕ E} {labels : List (ℝ≥0 ⊕ E)} {s t u : State} :
      H.Transition label s t → ExecutionTrace H labels t u →
      ExecutionTrace H (label :: labels) s u

variable {H : ClosedInvariantAutomaton L E n}

/-- Traces concatenate at a shared endpoint. -/
theorem ExecutionTrace.append {xs ys : List (ℝ≥0 ⊕ E)} {s t u : State}
    (hx : H.ExecutionTrace xs s t) (hy : H.ExecutionTrace ys t u) :
    H.ExecutionTrace (xs ++ ys) s u := by
  induction hx generalizing ys u with
  | nil => exact hy
  | cons hstep _ ih => exact .cons hstep (ih hy)

/-- Splitting the label list at any given position splits the trace at some intermediate state. -/
theorem executionTrace_append_iff (xs ys : List (ℝ≥0 ⊕ E)) (s t : State) :
    H.ExecutionTrace (xs ++ ys) s t ↔
      ∃ u, H.ExecutionTrace xs s u ∧ H.ExecutionTrace ys u t := by
  constructor
  · intro h
    induction xs generalizing s with
    | nil => exact ⟨s, .nil s, h⟩
    | cons label xs ih =>
      cases h with
      | cons hstep hrest =>
        obtain ⟨u, hx, hy⟩ := ih _ hrest
        exact ⟨u, .cons hstep hx, hy⟩
  · rintro ⟨_, hx, hy⟩
    exact hx.append hy

/-- A labelled trace witnesses a finite execution when its labels are forgotten. -/
theorem ExecutionTrace.executes {xs : List (ℝ≥0 ⊕ E)} {s t : State}
    (hx : H.ExecutionTrace xs s t) : H.Executes s t := by
  apply (H.executes_iff_timedPath s t).mpr
  induction hx with
  | nil => exact .refl
  | cons hstep _ ih => exact (Relation.ReflTransGen.single ⟨_, hstep⟩).trans ih

/-- Every finite execution admits an ordered list of transition labels. The trace need not be
unique, since an execution relates only the endpoints. -/
theorem executes_iff_exists_trace (s t : State) :
    H.Executes s t ↔ ∃ labels, H.ExecutionTrace labels s t := by
  constructor
  · intro hx
    have path := (H.executes_iff_timedPath s t).mp hx
    clear hx
    induction path with
    | refl => exact ⟨[], .nil s⟩
    | tail _ hstep ih =>
      obtain ⟨labels, hlabels⟩ := ih
      obtain ⟨label, hlabel⟩ := hstep
      exact ⟨labels ++ [label], hlabels.append (.cons hlabel (.nil _))⟩
  · rintro ⟨_, h⟩
    exact h.executes

end ControlTheory.Hybrid.ClosedInvariantAutomaton
