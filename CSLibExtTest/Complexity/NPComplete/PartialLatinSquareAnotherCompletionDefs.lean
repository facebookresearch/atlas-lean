/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartialLatinSquareAnotherCompletionDefs

namespace MetaMathlibExt.Complexity.NPComplete.PartialLatinSquareAnotherCompletion

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open LatinSquareCompletion

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : PartialLatinSquareAnotherCompletionInstance) :
    partialLatinSquareAnotherCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ PartialLatinSquareAnotherCompletionFeasible i := by
  simp [partialLatinSquareAnotherCompletionDec, bitDecode_bitEncode]

/-- The full matrix `C` is an `n × n` Latin square completing the partial square `M`, checked
entry by entry, given that its rows and columns are permutations. -/
private theorem isCompletion_of {n : ℕ} {M C : List (List ℕ)}
    (hw : LatinSquareCompletion.WellFormed (n, C))
    (hnz : ∀ r < n, ∀ c < n, entry C r c ≠ 0)
    (hagree : ∀ r < n, ∀ c < n, entry M r c = 0 ∨ entry M r c = entry C r c)
    (hrows : ∀ r < n, (C.getD r []).Perm ((List.range n).map (· + 1)))
    (hcols : ∀ c < n, ((List.range n).map fun r => (C.getD r []).getD c 0).Perm
      ((List.range n).map (· + 1))) :
    IsCompletion (n, M) C :=
  ⟨hw, hnz, hagree, C, hw.2.1, hw.2.2.1, fun _ _ _ _ => Or.inr rfl, hrows, hcols⟩

/-- The blank `2 × 2` square with the given completion `[[1, 2], [2, 1]]`. -/
private abbrev blank2 : PartialLatinSquareAnotherCompletionInstance :=
  ((2, [[0, 0], [0, 0]]), [[1, 2], [2, 1]])

/-- `[[1, 2], [2, 1]]` completes the blank `2 × 2` square. -/
private theorem blank2_given : IsCompletion blank2.1 blank2.2 :=
  isCompletion_of
    (by unfold LatinSquareCompletion.WellFormed; decide)
      (by decide) (by decide) (by decide) (by decide)

/-- The blank `2 × 2` square has the other completion `[[2, 1], [1, 2]]`. -/
example : partialLatinSquareAnotherCompletionDec (bitEncode blank2) = true :=
  (dec_bitEncode _).2 ⟨⟨(by unfold LatinSquareCompletion.WellFormed; decide), blank2_given⟩,
    [[2, 1], [1, 2]],
    isCompletion_of
    (by unfold LatinSquareCompletion.WellFormed; decide)
      (by decide) (by decide) (by decide) (by decide), by decide⟩

/-- The blank `1 × 1` square with the given completion `[[1]]`. -/
private abbrev blank1 : PartialLatinSquareAnotherCompletionInstance := ((1, [[0]]), [[1]])

/-- The only `1 × 1` completion is `[[1]]`: one row of one entry, nonzero and at most `1`. So no
completion differs from the given one. -/
private theorem blank1_infeasible : ¬ PartialLatinSquareAnotherCompletionFeasible blank1 := by
  rintro ⟨C, ⟨⟨-, hlen, hrows, hent⟩, hnz, -, -⟩, hne⟩
  obtain ⟨row, rfl⟩ := List.length_eq_one_iff.1 hlen
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 (hrows row (by simp))
  have hx := hent [x] (by simp) x (by simp)
  have hx0 := hnz 0 (by decide) 0 (by decide)
  simp only [entry] at hx0
  simp at hx0
  exact hne (by rw [show x = 1 by change x ≤ 1 at hx; omega])

/-- The decision problem rejects `blank1`, a well-formed instance. -/
example : partialLatinSquareAnotherCompletionDec (bitEncode blank1) = false := by
  cases hd : partialLatinSquareAnotherCompletionDec (bitEncode blank1)
  · rfl
  · exact absurd ((dec_bitEncode _).1 hd).2 blank1_infeasible

/-- `blank1` is well formed: `[[1]]` completes `[[0]]`. -/
example : WellFormed blank1 :=
  ⟨(by unfold LatinSquareCompletion.WellFormed; decide), isCompletion_of
    (by unfold LatinSquareCompletion.WellFormed; decide)
      (by decide) (by decide) (by decide) (by decide)⟩

/-- A completion must agree with the given entries: `[[2, 1], [1, 2]]` does not complete
`[[1, 0], [0, 0]]`, whose top-left entry is `1`. -/
example : ¬ IsCompletion (2, [[1, 0], [0, 0]]) [[2, 1], [1, 2]] := fun h =>
  absurd h.2.2.1 (by decide)

/-- Entries outside the matrix read as `0` (`getD`). -/
example : entry [[1, 2]] 1 0 = 0 ∧ entry [[1, 2]] 0 5 = 0 := by decide

/-- Malformed: the given matrix `[[1, 2], [2, 0]]` has a blank. The feasibility predicate alone
accepts the instance, since `[[1, 2], [2, 1]]` completes the blank square and differs from it;
`WellFormed` rejects it, because the given matrix must be a full completion. -/
example : PartialLatinSquareAnotherCompletionFeasible
      ((2, [[0, 0], [0, 0]]), [[1, 2], [2, 0]]) ∧
    ¬ WellFormed ((2, [[0, 0], [0, 0]]), [[1, 2], [2, 0]]) :=
  ⟨⟨[[1, 2], [2, 1]], blank2_given, by decide⟩, fun h => absurd h.2.2.1 (by decide)⟩

/-- Malformed: a partial square with a row of the wrong length. -/
example : ¬ WellFormed ((2, [[0], [0, 0]]), [[1, 2], [2, 1]]) := fun h =>
  absurd h.1 (by unfold LatinSquareCompletion.WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : partialLatinSquareAnotherCompletionDec [true] = false := by
  have h : bitDecode (α := PartialLatinSquareAnotherCompletionInstance) [true] = none := rfl
  simp [partialLatinSquareAnotherCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.PartialLatinSquareAnotherCompletion
