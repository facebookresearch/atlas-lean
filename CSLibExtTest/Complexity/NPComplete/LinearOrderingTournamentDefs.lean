/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.LinearOrderingTournamentDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.LinearOrderingTournament

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : LinearOrderingTournamentInstance) :
    linearOrderingTournamentDec (bitEncode i) = true ↔ WellFormed i ∧
        LinearOrderingTournamentFeasible i := by
  simp [linearOrderingTournamentDec, bitDecode_bitEncode]

/-- The cyclic tournament `0 → 1 → 2 → 0` with bound `K`. -/
private abbrev cyclic (K : ℕ) : LinearOrderingTournamentInstance := (3, [(0, 1), (1, 2), (2, 0)], K)

set_option synthInstance.maxSize 512 in
/-- The order `0, 1, 2` sends the arcs `0 → 1` and `1 → 2` forward: the decision problem accepts
`K = 2`. -/
example : linearOrderingTournamentDec (bitEncode (cyclic 2)) = true := by
  have hw : WellFormed (cyclic 2) := by unfold WellFormed; decide
  have hf : LinearOrderingTournamentFeasible (cyclic 2) :=
    ⟨[0, 1, 2], by decide, [(0, 1), (1, 2)], by decide, by decide, by decide⟩
  simp [linearOrderingTournamentDec, bitDecode_bitEncode, hw, hf]

set_option synthInstance.maxSize 512 in
/-- All three arcs of a cycle cannot go forward in one order: the decision problem rejects
`K = 3`. -/
example : WellFormed (cyclic 3) ∧ linearOrderingTournamentDec (bitEncode (cyclic 3)) = false := by
  have hf : ¬ LinearOrderingTournamentFeasible (cyclic 3) := by
    rintro ⟨ord, -, fw, hsub, hlen, hfw⟩
    have he : fw = [(0, 1), (1, 2), (2, 0)] := hsub.eq_of_length_le (by simpa using hlen)
    subst he
    have h₁ := hfw (0, 1) (by simp)
    have h₂ := hfw (1, 2) (by simp)
    have h₃ := hfw (2, 0) (by simp)
    simp only at h₁ h₂ h₃
    omega
  exact ⟨by unfold WellFormed; decide, by simp [linearOrderingTournamentDec, bitDecode_bitEncode,
      hf]⟩

set_option synthInstance.maxSize 512 in
/-- Without the pair `0 2` the arcs are not a tournament, though the order `0, 1, 2` sends both
forward: the decision problem rejects it. -/
example : LinearOrderingTournamentFeasible ((3, [(0, 1), (1, 2)],
    2) : LinearOrderingTournamentInstance) ∧
    linearOrderingTournamentDec (bitEncode ((3, [(0, 1), (1, 2)],
        2) : LinearOrderingTournamentInstance)) = false := by
  have hw : ¬ WellFormed ((3, [(0, 1), (1, 2)], 2) : LinearOrderingTournamentInstance) :=
      by unfold WellFormed; decide
  exact ⟨⟨[0, 1, 2], by decide, [(0, 1), (1, 2)], by decide, by decide, by decide⟩,
    by simp [linearOrderingTournamentDec, bitDecode_bitEncode, hw]⟩

set_option synthInstance.maxSize 512 in
/-- Both orientations of a pair are malformed, though the order `0, 1` sends `0 → 1` forward. -/
example : LinearOrderingTournamentFeasible ((2, [(0, 1), (1, 0)],
    1) : LinearOrderingTournamentInstance) ∧
    ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : LinearOrderingTournamentInstance) :=
  ⟨⟨[0, 1], by decide, [(0, 1)], by decide, by decide, by decide⟩, by unfold WellFormed; decide⟩

set_option synthInstance.maxSize 512 in
/-- The empty tournament is trivially feasible with `K = 0`, but it needs a vertex. -/
example : LinearOrderingTournamentFeasible ((0, [], 0) : LinearOrderingTournamentInstance) ∧
    ¬ WellFormed ((0, [], 0) : LinearOrderingTournamentInstance) :=
  ⟨⟨[], by decide, [], by decide, le_rfl, by simp⟩, by unfold WellFormed; decide⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : linearOrderingTournamentDec [true] = false := by
  have h : bitDecode (α := LinearOrderingTournamentInstance) [true] = none := rfl
  simp [linearOrderingTournamentDec, h]

end MetaMathlibExt.Complexity.NPComplete.LinearOrderingTournament
