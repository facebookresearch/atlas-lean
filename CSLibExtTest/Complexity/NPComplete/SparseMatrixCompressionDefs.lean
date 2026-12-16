/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SparseMatrixCompressionDefs

namespace MetaMathlibExt.Complexity.NPComplete.SparseMatrixCompression

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : SparseMatrixCompressionInstance) :
    sparseMatrixCompressionDec (bitEncode i) = true ↔
      WellFormed i ∧ SparseMatrixCompressionFeasible i := by
  simp [sparseMatrixCompressionDec, bitDecode_bitEncode]

/-- The diagonal `2 × 2` matrix. -/
private abbrev diag (K : ℕ) : SparseMatrixCompressionInstance :=
  (2, [[true, false], [false, true]], K)

/-- The all-ones `2 × 2` matrix. -/
private abbrev ones (K : ℕ) : SparseMatrixCompressionInstance :=
  (2, [[true, true], [true, true]], K)

/-- With `K = 1` both rows sit at shift `0`, and `b = [1, 2, 0]` stores the diagonal. -/
example : sparseMatrixCompressionDec (bitEncode (diag 1)) = true := by
  have hw : WellFormed (diag 1) := by unfold WellFormed; decide
  have hf : SparseMatrixCompressionFeasible (diag 1) :=
    ⟨[1, 2, 0], rfl, by decide, fun _ => 0, by decide⟩
  simp [sparseMatrixCompressionDec, bitDecode_bitEncode, hw, hf]

/-- With `K = 1` both rows of the all-ones matrix sit at shift `0`, so `b[0]` would be both
`1` and `2`. -/
private theorem ones_infeasible : ¬ SparseMatrixCompressionFeasible (ones 1) := by
  rintro ⟨b, -, -, s, h⟩
  have hs : ∀ r, s r = 0 := fun r => Subsingleton.elim _ _
  have h0 := (h 0 0).1 rfl
  have h1 := (h 1 0).1 rfl
  simp only [hs] at h0 h1
  simp at h0 h1
  omega

/-- The decision problem rejects the well-formed all-ones matrix with `K = 1`. -/
example : WellFormed (ones 1) ∧ sparseMatrixCompressionDec (bitEncode (ones 1)) = false :=
  ⟨by unfold WellFormed; decide,
    by simp [sparseMatrixCompressionDec, bitDecode_bitEncode, ones_infeasible]⟩

/-- A row with too many entries is malformed, although the entries past `n` are never read. -/
example : SparseMatrixCompressionFeasible (1, [[true, true]], 1) ∧
    ¬ WellFormed ((1, [[true, true]], 1) : SparseMatrixCompressionInstance) :=
  ⟨⟨[1, 0], rfl, by decide, fun _ => 0, by decide⟩, by unfold WellFormed; decide⟩

/-- A bound `K` above `mn` is malformed, although extra room only helps. -/
example : SparseMatrixCompressionFeasible (1, [[true]], 2) ∧
    ¬ WellFormed ((1, [[true]], 2) : SparseMatrixCompressionInstance) :=
  ⟨⟨[1, 0, 0], rfl, by decide, fun _ => 0, by decide⟩, by unfold WellFormed; decide⟩

/-- A missing entry reads as `false`: `(rows.getD 0 []).getD 5 false = false`. -/
example : (([[true]] : List (List Bool)).getD 0 []).getD 5 false = false := rfl

/-- A lone continuation bit is a truncated instance encoding. -/
example : sparseMatrixCompressionDec [true] = false := by
  have h : bitDecode (α := SparseMatrixCompressionInstance) [true] = none := rfl
  simp [sparseMatrixCompressionDec, h]

end MetaMathlibExt.Complexity.NPComplete.SparseMatrixCompression
