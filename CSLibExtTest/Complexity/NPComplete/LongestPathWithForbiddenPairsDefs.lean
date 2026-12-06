/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.LongestPathWithForbiddenPairsDefs

namespace MetaMathlibExt.Complexity.NPComplete.LongestPathWithForbiddenPairs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The path `0 - 1 - 2` with forbidden pairs `C`, asking for a path of `2` edges. -/
private abbrev path (C : List (ℕ × ℕ)) : LongestPathWithForbiddenPairsInstance :=
  (3, [(0, 1), (1, 2)], C, 2)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : LongestPathWithForbiddenPairsInstance) :
    longestPathWithForbiddenPairsDec (bitEncode i) = true ↔
      WellFormed i ∧ LongestPathWithForbiddenPairsFeasible i := by
  simp [longestPathWithForbiddenPairsDec, bitDecode_bitEncode]

/-- Without forbidden pairs the whole path `0, 1, 2` qualifies. -/
private theorem free_feasible : LongestPathWithForbiddenPairsFeasible (path []) :=
  ⟨[0, 1, 2], by decide, by decide, by decide, by decide, by simp⟩

/-- The decision problem accepts the path without forbidden pairs. -/
example : longestPathWithForbiddenPairsDec (bitEncode (path [])) = true := by
  have hw : WellFormed (path []) := by unfold WellFormed; decide
  simp [longestPathWithForbiddenPairsDec, bitDecode_bitEncode, hw, free_feasible]

/-- A pair of equal vertices forbids nothing. -/
private theorem loopPair_feasible : LongestPathWithForbiddenPairsFeasible (path [(1, 1)]) :=
  ⟨[0, 1, 2], by decide, by decide, by decide, by decide, by simp⟩

/-- The decision problem accepts the path with the harmless pair `(1, 1)`. -/
example : longestPathWithForbiddenPairsDec (bitEncode (path [(1, 1)])) = true := by
  have hw : WellFormed (path [(1, 1)]) := by unfold WellFormed; decide
  simp [longestPathWithForbiddenPairsDec, bitDecode_bitEncode, hw, loopPair_feasible]

/-- A path with three distinct vertices below `3` uses all of `0, 1, 2`, including the forbidden
pair `(0, 2)`. -/
private theorem forbidden_infeasible : ¬ LongestPathWithForbiddenPairsFeasible (path [(0, 2)]) := by
  rintro ⟨p, hlen, hnd, hlt, -, hc⟩
  have hsub : p.toFinset ⊆ Finset.range 3 := fun v hv =>
    Finset.mem_range.mpr (hlt v (List.mem_toFinset.mp hv))
  have hcard : (Finset.range 3).card ≤ p.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, Finset.card_range]
    exact hlen
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have h0 : 0 ∈ p := List.mem_toFinset.mp (heq ▸ by simp)
  have h2 : 2 ∈ p := List.mem_toFinset.mp (heq ▸ by simp)
  exact absurd (hc _ (List.mem_singleton_self _) h0 h2) (by decide)

/-- The decision problem rejects the well-formed path with the forbidden pair `(0, 2)`. -/
example : WellFormed (path [(0, 2)]) ∧
    longestPathWithForbiddenPairsDec (bitEncode (path [(0, 2)])) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [longestPathWithForbiddenPairsDec, bitDecode_bitEncode, forbidden_infeasible]

/-- A forbidden pair naming a vertex out of range never meets the path, so feasibility alone
holds. -/
private theorem outOfRange_feasible : LongestPathWithForbiddenPairsFeasible (path [(0, 5)]) :=
  ⟨[0, 1, 2], by decide, by decide, by decide, by decide, by simp⟩

/-- Well-formedness keeps forbidden pairs in range, so the decision problem rejects it. -/
example : ¬ WellFormed (path [(0, 5)]) ∧
    longestPathWithForbiddenPairsDec (bitEncode (path [(0, 5)])) = false := by
  have hw : ¬ WellFormed (path [(0, 5)]) := by unfold WellFormed; decide
  exact ⟨hw, by simp [longestPathWithForbiddenPairsDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the bound `0`, and an edge listed in both directions. -/
example : ¬ WellFormed ((3, [(0, 1)], [], 0) : LongestPathWithForbiddenPairsInstance) ∧
    ¬ WellFormed ((3, [(0, 1), (1, 0)], [], 1) : LongestPathWithForbiddenPairsInstance) := by
  constructor <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : longestPathWithForbiddenPairsDec [true] = false := by
  have h : bitDecode (α := LongestPathWithForbiddenPairsInstance) [true] = none := rfl
  simp [longestPathWithForbiddenPairsDec, h]

end MetaMathlibExt.Complexity.NPComplete.LongestPathWithForbiddenPairs
