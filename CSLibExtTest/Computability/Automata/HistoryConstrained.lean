/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.HistoryConstrained
import Mathlib.Data.Fintype.Basic

/-! # Prefix-guarded runs and acceptance edge cases -/

namespace Cslib.HistoryConstrainedSystem

-- On `true` go from false to true; on `false` the true state has a self-loop.
-- The two guards require respectively the empty prefix and the prefix `[true]`.
private def fixture : HistoryConstrainedSystem Bool Bool where
  lts := ⟨fun s a t => t = true ∧ a ≠ s⟩
  initial := false
  guard s _ _ := if s = true then {[true]} else {[]}

private def finalTrue (_ : List Bool) (states : List Bool) : Prop :=
  states.getLast? = some true

example : fixture.IsDeterministic :=
  ⟨fun _ _ _ _ ht hu => ht.1.trans hu.1.symm⟩

-- Both transitions test the prefix before the next label is read.
example : [true, false] ∈ fixture.language finalTrue := by
  change fixture.Accepts finalTrue [true, false]
  refine ⟨[true, true], ?_, rfl⟩
  simp [fixture, Runs, RunsFrom]

-- The underlying self-loop remains present, but the prefix after two steps no longer fits.
example : fixture.lts.Tr true false true ∧
    ¬ fixture.Runs [true, false, false] [true, true, true] := by
  simp [fixture, Runs, RunsFrom]

-- A run must supply exactly one successor for each consumed label.
example : fixture.Runs [] [] ∧ ¬ fixture.Runs [true] [] ∧ ¬ fixture.Runs [] [true] := by
  simp [Runs, RunsFrom]

-- On the empty word the acceptance condition sees the initial state, not an empty path.
example : fixture.Accepts (fun _ states => states = [false]) [] :=
  ⟨[], trivial, rfl⟩

example : ¬ fixture.Accepts finalTrue [] := by
  rintro ⟨states, hrun, hfinal⟩
  cases states with
  | nil => simp [finalTrue, fixture] at hfinal
  | cons t ts => simp [Runs, RunsFrom] at hrun

private inductive PathState where
  | start | first | second | finish

private def ordered : HistoryConstrainedSystem PathState Bool where
  lts := ⟨fun s a t => match s, a, t with
    | .start, true, .first | .first, false, .second | .second, true, .finish => True
    | _, _, _ => False⟩
  initial := .start
  guard s _ _ := match s with
    | .second => {[true, false]}
    | _ => Set.univ

-- The third step tests the ordered prefix [true, false]; acceptance sees the full state path.
example : ordered.Accepts
    (fun word states => word = [true, false, true] ∧
      states = [.start, .first, .second, .finish]) [true, false, true] := by
  refine ⟨[.first, .second, .finish], ?_, rfl, rfl⟩
  simp [ordered, Runs, RunsFrom]

example : ¬ ordered.RunsFrom .second [false, true] [true] [.finish] := by
  simp [ordered, RunsFrom]

-- The guard is universal on this triple, but there is no underlying edge.
example : [true] ∈ ordered.guard .first false .finish ∧
    ¬ ordered.RunsFrom .first [true] [false] [.finish] := by
  simp [ordered, RunsFrom]

private def hiddenBranch : HistoryConstrainedSystem Bool Bool where
  lts := ⟨fun s a _ => s = false ∧ a = true⟩
  initial := false
  guard _ _ t := if t = true then Set.univ else ∅

-- The empty guard hides the second destination, but the underlying LTS still branches.
example : hiddenBranch.Runs [true] [true] ∧ ¬ hiddenBranch.Runs [true] [false] := by
  simp [hiddenBranch, Runs, RunsFrom]

example : ¬ hiddenBranch.IsDeterministic := by
  intro h
  change hiddenBranch.lts.Deterministic at h
  obtain ⟨unique⟩ := h
  have h₀ : hiddenBranch.lts.Tr false true false := ⟨rfl, rfl⟩
  have h₁ : hiddenBranch.lts.Tr false true true := ⟨rfl, rfl⟩
  have eq : (false : Bool) = true := unique _ _ _ _ h₀ h₁
  cases eq

private def classFixture (edgeGuard : Set (List Bool)) : HistoryConstrainedSystem Bool Bool where
  lts := ⟨fun s a t => s = true ∧ a = false ∧ t = true⟩
  initial := false
  guard s a t := if s = true ∧ a = false ∧ t = true then edgeGuard else ∅

private def acceptsInitial (word : List Bool) (states : List Bool) : Prop :=
  word = [] ∧ states = [false]

private def isolatedInitial (U : LTS Bool Bool) (q : Bool)
    (accepting : List Bool → List Bool → Prop) : Prop :=
  q = false ∧ accepting [] [q] ∧ ∀ a t, ¬ U.Tr q a t

private def onlyUniversal : Set (Set (List Bool)) := {Set.univ}

private theorem empty_not_universal : (∅ : Set (List Bool)) ≠ Set.univ := by
  intro eq
  have h : ([] : List Bool) ∈ (∅ : Set (List Bool)) := by
    rw [eq]
    exact Set.mem_univ _
  simpa using h

-- X checks that the initial state is isolated. An out-of-class guard on a non-edge is ignored.
example : (classFixture Set.univ).guard false false true ∉ onlyUniversal ∧
    (classFixture Set.univ).IsOfClass acceptsInitial isolatedInitial onlyUniversal := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [classFixture, onlyUniversal] using empty_not_universal
  · simp [classFixture, acceptsInitial, isolatedInitial]
  · intro s a t h
    change s = true ∧ a = false ∧ t = true at h
    rcases h with ⟨rfl, rfl, rfl⟩
    simp [classFixture, onlyUniversal]

-- The sole actual edge is an unreachable self-loop, but its guard is still constrained by Y.
example : ¬ (classFixture ∅).IsOfClass acceptsInitial isolatedInitial onlyUniversal := by
  intro h
  have hguard := h.2 true false true (show (classFixture ∅).lts.Tr true false true from
    ⟨rfl, rfl, rfl⟩)
  exact empty_not_universal (by simpa [classFixture, onlyUniversal] using hguard)

end Cslib.HistoryConstrainedSystem
