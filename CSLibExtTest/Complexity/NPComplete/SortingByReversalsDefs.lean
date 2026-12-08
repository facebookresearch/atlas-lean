/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SortingByReversalsDefs

namespace MetaMathlibExt.Complexity.NPComplete.SortingByReversals

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : SortingByReversalsInstance) :
    sortingByReversalsDec (bitEncode i) = true ↔ WellFormed i ∧ SortingByReversalsFeasible i := by
  simp [sortingByReversalsDec, bitDecode_bitEncode]

/-- One reversal of positions `0`, `1` sorts `2 1`. -/
example : sortingByReversalsDec (bitEncode (([2, 1], 1) : SortingByReversalsInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, [(0, 1)], le_rfl, by simp, rfl⟩

/-- With no reversals the list stays `2 1`, which is not sorted. -/
private theorem none_infeasible :
    ¬ SortingByReversalsFeasible (([2, 1], 0) : SortingByReversalsInstance) := by
  rintro ⟨ops, hlen, -, h⟩
  have : ops = [] := List.length_eq_zero_iff.1 (by change _ ≤ 0 at hlen; omega)
  subst this
  exact absurd h (by decide)

/-- The decision problem rejects `2 1` with bound `0`, a well-formed instance. -/
example : sortingByReversalsDec (bitEncode (([2, 1], 0) : SortingByReversalsInstance)) = false := by
  cases hd : sortingByReversalsDec (bitEncode (([2, 1], 0) : SortingByReversalsInstance))
  · rfl
  · exact absurd ((dec_bitEncode _).1 hd).2 none_infeasible

/-- A reversal reverses a whole interval: `ρ(0, 2)` turns `3 2 1` into `1 2 3`, so one reversal
sorts it. -/
example : reversal [3, 2, 1] 0 2 = [1, 2, 3] ∧
    SortingByReversalsFeasible (([3, 2, 1], 1) : SortingByReversalsInstance) :=
  ⟨rfl, [(0, 2)], le_rfl, by simp, rfl⟩

/-- Reversals need `i < j`: the trivial reversal `(0, 0)` does not count. -/
example : ¬ (∀ o ∈ [((0 : ℕ), (0 : ℕ))], o.1 < o.2 ∧ o.2 < 1) := by decide

/-- Malformed: `1 1` is not a permutation. Reversals keep the entries, so it can never become
`1 2`; `WellFormed` rejects it. -/
example : ¬ WellFormed (([1, 1], 0) : SortingByReversalsInstance) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : sortingByReversalsDec [true] = false := by
  have h : bitDecode (α := SortingByReversalsInstance) [true] = none := rfl
  simp [sortingByReversalsDec, h]

end MetaMathlibExt.Complexity.NPComplete.SortingByReversals
