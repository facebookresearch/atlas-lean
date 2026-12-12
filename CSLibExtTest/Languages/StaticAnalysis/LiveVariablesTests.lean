/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.StaticAnalysis.LiveVariables

/-!
# Tests for live-variables analysis

A straight-line control-flow graph exercises declarations, assignments, branch conditions,
outputs, and exits. Its least solution is computed from the node equations, starting at exit.
-/

namespace Cslib.StaticAnalysis.LiveVariables.Tests

/-- A straight-line graph with nodes `0 → 1 → 2 → 3 → 4`. It declares both variables, assigns
variable `0` from an expression reading variable `1`, tests variable `0`, outputs variable `0`,
and exits. -/
def line : CFG (Fin 5) (Fin 2) where
  graph := ⟨fun a _ b => b.val = a.val + 1⟩
  kind v :=
    if v = 0 then .declare Set.univ
    else if v = 1 then .assign 0 {1}
    else if v = 2 then .branch {0}
    else if v = 3 then .output {0}
    else .exit

/-- A non-exit node of `line` has exactly its next numbered node as successor. -/
theorem join_line_succ (x : Fin 5 → Set (Fin 2)) (v : Fin 5) (hv : v.val < 4) :
    join line x v = x ⟨v.val + 1, by omega⟩ := by
  ext X
  simp only [mem_join]
  constructor
  · rintro ⟨w, hw, hX⟩
    have hw' : w = ⟨v.val + 1, by omega⟩ := by
      ext
      exact hw
    simpa [hw'] using hX
  · intro hX
    exact ⟨⟨v.val + 1, by omega⟩, rfl, hX⟩

/-- Nothing is live before exit. -/
theorem line_exit : liveVariables line 4 = ∅ :=
  liveVariables_exit line (by simp [line])

/-- The output reads variable `0`. -/
theorem line_output : liveVariables line 3 = {0} := by
  rw [liveVariables_output line (read := {0}) (by simp [line]),
    join_line_succ _ _ (by decide)]
  change liveVariables line 4 ∪ {0} = {0}
  rw [line_exit]
  simp

/-- The branch condition also reads variable `0`. -/
theorem line_branch : liveVariables line 2 = {0} := by
  rw [liveVariables_branch line (read := {0}) (by simp [line]),
    join_line_succ _ _ (by decide)]
  change liveVariables line 3 ∪ {0} = {0}
  rw [line_output]
  simp

/-- Assigning variable `0` kills its old value and reading variable `1` generates variable `1`. -/
theorem line_assign : liveVariables line 1 = {1} := by
  rw [liveVariables_assign line (X := 0) (read := {1}) (by simp [line]),
    join_line_succ _ _ (by decide)]
  change (liveVariables line 2 \ {0}) ∪ {1} = {1}
  rw [line_branch]
  simp

/-- Declaring both program variables removes them from the live set. -/
theorem line_declare : liveVariables line 0 = ∅ := by
  rw [liveVariables_declare line (declared := Set.univ) (by simp [line]),
    join_line_succ _ _ (by decide)]
  change liveVariables line 1 \ Set.univ = ∅
  rw [line_assign]
  simp

end Cslib.StaticAnalysis.LiveVariables.Tests
