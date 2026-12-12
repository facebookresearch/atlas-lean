/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Games.Go.Certificate

@[expose] public section

namespace Go
universe u v w
namespace GameSpec

/-- Optional finite executable access to an otherwise arbitrary specification.
Actions may overgenerate, but successors/results must match the relations
exactly, and every legal action must be generated. -/
structure Executable (g : GameSpec.{u, v, w}) where
  actions : g.State → List g.Action
  successors : g.State → g.Action → List g.State
  actions_complete : ∀ {s m t}, g.Step s m t → m ∈ actions s
  successors_correct : ∀ s m t, t ∈ successors s m ↔ g.Step s m t
  terminal : g.State → Bool
  terminal_correct : ∀ s, terminal s = true ↔ g.Terminal s
  results : g.State → List g.Result
  results_correct : ∀ s o, o ∈ results s ↔ g.ResultAt s o

namespace Executable
variable {g : GameSpec.{u, v, w}} (e : g.Executable)

def targets (s : g.State) : List g.State := (e.actions s).flatMap (e.successors s)

theorem mem_targets (s : g.State) (t : g.State) :
    t ∈ e.targets s ↔ ∃ m, g.Step s m t := by
  constructor
  · intro h
    obtain ⟨m, _, h⟩ := List.mem_flatMap.mp h
    exact ⟨m, (e.successors_correct s m t).mp h⟩
  · rintro ⟨m, h⟩
    exact List.mem_flatMap.mpr ⟨m, e.actions_complete h,
      (e.successors_correct s m t).mpr h⟩

def leafOK (goal : g.Result → Prop) [DecidablePred goal] (s : g.State) : Bool :=
  e.terminal s && (!(e.results s).isEmpty && (e.results s).all (fun o => decide (goal o)))

theorem not_isEmpty_exists {α : Type*} (xs : List α) (h : (!xs.isEmpty) = true) :
    ∃ x, x ∈ xs := by
  cases xs with
  | nil => simp at h
  | cons x xs => exact ⟨x, by simp⟩

theorem leafOK_sound (goal : g.Result → Prop) [DecidablePred goal] (s : g.State)
    (h : e.leafOK goal s = true) :
    g.Terminal s ∧ (∃ o, g.ResultAt s o) ∧ (∀ o, g.ResultAt s o → goal o) := by
  have parts : e.terminal s = true ∧ (!(e.results s).isEmpty) = true ∧
      (∀ o ∈ e.results s, goal o) := by
    simpa only [leafOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] using h
  obtain ⟨terminal, nonempty, allGood⟩ := parts
  obtain ⟨o, ho⟩ := not_isEmpty_exists (e.results s) nonempty
  refine ⟨(e.terminal_correct s).mp terminal, ⟨o, (e.results_correct s o).mp ho⟩, ?_⟩
  intro o ho
  exact allGood o ((e.results_correct s o).mpr ho)

end Executable
end GameSpec
end Go
