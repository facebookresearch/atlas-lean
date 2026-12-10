/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PluralityConstructiveControlDeletingCandidatesDefs

namespace MetaMathlibExt.Complexity.NPComplete.PluralityConstructiveControlDeletingCandidates

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : PluralityConstructiveControlDeletingCandidatesInstance) :
    pluralityConstructiveControlDeletingCandidatesDec (bitEncode i) = true ↔
      WellFormed i ∧ PluralityConstructiveControlDeletingCandidatesFeasible i := by
  simp [pluralityConstructiveControlDeletingCandidatesDec, bitDecode_bitEncode]

/-- Three candidates, `p = 0`; two votes `0 1 2` and three votes `1 0 2`; at most `k`
deletions. -/
private abbrev three (k : ℕ) : PluralityConstructiveControlDeletingCandidatesInstance :=
  (3, 0, [[0, 1, 2], [0, 1, 2], [1, 0, 2], [1, 0, 2], [1, 0, 2]], k)

/-- Plurality scores among the remaining candidates: `1` leads with `3` votes to `2`. -/
example : pluralityScore (three 1).2.2.1 (Finset.range 3) 1 = 3 ∧
    pluralityScore (three 1).2.2.1 (Finset.range 3) 0 = 2 := by decide

/-- Deleting candidate `1` hands its three votes to `p`. -/
private theorem delete_one : PluralityConstructiveControlDeletingCandidatesFeasible (three 1) :=
  ⟨{1}, by decide, by decide, by decide, by unfold IsUniquePluralityWinner; decide⟩

/-- With no deletion `1` beats `p`. -/
private theorem no_delete : ¬ PluralityConstructiveControlDeletingCandidatesFeasible (three 0) := by
  rintro ⟨E, -, -, hk, hw⟩
  have : E = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
  subst this
  revert hw
  unfold IsUniquePluralityWinner
  decide

/-- The decision problem accepts `three 1`. -/
example : pluralityConstructiveControlDeletingCandidatesDec (bitEncode (three 1)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, delete_one⟩

/-- It rejects the well-formed instance `three 0`. -/
example : WellFormed (three 0) ∧
    pluralityConstructiveControlDeletingCandidatesDec (bitEncode (three 0)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [pluralityConstructiveControlDeletingCandidatesDec, bitDecode_bitEncode, no_delete]

/-- Malformed: a vote that lists only `0`, though `p` then wins with no deletion. -/
example : PluralityConstructiveControlDeletingCandidatesFeasible (2, 0, [[0]], 0) ∧
    ¬ WellFormed ((2, 0, [[0]], 0) : PluralityConstructiveControlDeletingCandidatesInstance) :=
  ⟨⟨∅, by decide, by decide, by decide, by unfold IsUniquePluralityWinner; decide⟩,
    by unfold WellFormed; decide⟩

/-- Malformed: `p` is not a candidate. -/
example : ¬ WellFormed ((2, 2, [[0, 1]], 0) :
    PluralityConstructiveControlDeletingCandidatesInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : pluralityConstructiveControlDeletingCandidatesDec [true] = false := by
  have h : bitDecode (α := PluralityConstructiveControlDeletingCandidatesInstance) [true] =
      none := rfl
  simp [pluralityConstructiveControlDeletingCandidatesDec, h]

end MetaMathlibExt.Complexity.NPComplete.PluralityConstructiveControlDeletingCandidates
