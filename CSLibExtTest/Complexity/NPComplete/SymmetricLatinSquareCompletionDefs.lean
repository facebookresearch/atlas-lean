/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SymmetricLatinSquareCompletionDefs

namespace MetaMathlibExt.Complexity.NPComplete.SymmetricLatinSquareCompletion

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open LatinSquareCompletion (LatinSquareCompletionInstance)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : LatinSquareCompletionInstance) :
    symmetricLatinSquareCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ SymmetricLatinSquareCompletionFeasible i := by
  simp [symmetricLatinSquareCompletionDec, bitDecode_bitEncode]

/-- The blank `1 × 1` square completes to the symmetric `[[1]]`. -/
example : symmetricLatinSquareCompletionDec
    (bitEncode ((1, [[0]]) : LatinSquareCompletionInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by unfold LatinSquareCompletion.WellFormed; decide, by decide,
    fun _ _ c hc c' hc' hne => absurd (by change c < 1 at hc; change c' < 1 at hc'; omega) hne⟩,
    [[1]], rfl, by simp, by decide, by decide, by decide, by decide⟩

/-- With `1` and `2` on the diagonal of a `2 × 2` square, row `0` forces `[1, 2]` and row `1`
forces `[1, 2]`, so column `1` reads `2, 2`: no completion exists, symmetric or not. -/
private theorem diag_infeasible : ¬ SymmetricLatinSquareCompletionFeasible
    ((2, [[1, 0], [0, 2]]) : LatinSquareCompletionInstance) := by
  rintro ⟨C, -, -, hag, hrowp, hcolp, -⟩
  have h00 : (C.getD 0 []).getD 0 0 = 1 := by
    rcases hag 0 (by decide) 0 (by decide) with h | h
    · exact absurd h (by decide)
    · exact h.symm
  have h11 : (C.getD 1 []).getD 1 0 = 2 := by
    rcases hag 1 (by decide) 1 (by decide) with h | h
    · exact absurd h (by decide)
    · exact h.symm
  have hr0 : (C.getD 0 []).Perm [1, 2] := hrowp 0 (by decide)
  have hc1 : [(C.getD 0 []).getD 1 0, (C.getD 1 []).getD 1 0].Perm [1, 2] := hcolp 1 (by decide)
  generalize C.getD 0 [] = row0 at h00 hr0 hc1
  generalize C.getD 1 [] = row1 at h11 hc1
  rw [h11] at hc1
  have hl := hr0.length_eq
  rcases row0 with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> simp at hl
  change a = 1 at h00
  subst h00
  have hb : [b].Perm [2] := (List.perm_cons 1).1 hr0
  rw [List.singleton_perm_singleton] at hb
  subst hb
  exact absurd (hc1.nodup_iff.2 (by decide)) (by decide)

set_option synthInstance.maxSize 1024 in
/-- The decision problem rejects that square, which is well formed (symmetric, no symbol twice
in a row). -/
example : WellFormed ((2, [[1, 0], [0, 2]]) : LatinSquareCompletionInstance) ∧
    symmetricLatinSquareCompletionDec
      (bitEncode ((2, [[1, 0], [0, 2]]) : LatinSquareCompletionInstance)) = false := by
  refine ⟨⟨by unfold LatinSquareCompletion.WellFormed; decide, by decide,
    by dsimp only; decide⟩, ?_⟩
  cases hd : symmetricLatinSquareCompletionDec
      (bitEncode ((2, [[1, 0], [0, 2]]) : LatinSquareCompletionInstance))
  · rfl
  · exact absurd ((dec_bitEncode _).1 hd).2 diag_infeasible

/-- The completion must be symmetric: `[[1, 2], [2, 1]]` is, and `[[1, 2, 3], [3, 1, 2],
[2, 3, 1]]`, a Latin square, is not. -/
example : (∀ r < 2, ∀ c < 2, entry [[1, 2], [2, 1]] r c = entry [[1, 2], [2, 1]] c r) ∧
    ¬ (∀ r < 3, ∀ c < 3, entry [[1, 2, 3], [3, 1, 2], [2, 3, 1]] r c =
      entry [[1, 2, 3], [3, 1, 2], [2, 3, 1]] c r) := by decide

/-- Malformed: the asymmetric partial square `[[0, 1], [0, 0]]`. The symmetric square
`[[2, 1], [1, 2]]` completes it, so the feasibility predicate alone accepts the instance;
`WellFormed` rejects the asymmetry. -/
example : SymmetricLatinSquareCompletionFeasible
      ((2, [[0, 1], [0, 0]]) : LatinSquareCompletionInstance) ∧
    ¬ WellFormed ((2, [[0, 1], [0, 0]]) : LatinSquareCompletionInstance) :=
  ⟨⟨[[2, 1], [1, 2]], rfl, by simp, by decide, by decide, by decide, by decide⟩,
    fun h => absurd h.2.1 (by decide)⟩

set_option synthInstance.maxSize 1024 in
/-- Malformed: a row with the symbol `1` twice. -/
example : ¬ WellFormed ((2, [[1, 1], [1, 0]]) : LatinSquareCompletionInstance) :=
  fun h => absurd h.2.2 (by dsimp only; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : symmetricLatinSquareCompletionDec [true] = false := by
  have h : bitDecode (α := LatinSquareCompletionInstance) [true] = none := rfl
  simp [symmetricLatinSquareCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.SymmetricLatinSquareCompletion
