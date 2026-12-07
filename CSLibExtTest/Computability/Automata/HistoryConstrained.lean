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
  fun _ _ _ _ ht hu => ht.1.trans hu.1.symm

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

end Cslib.HistoryConstrainedSystem
