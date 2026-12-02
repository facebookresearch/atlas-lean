/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryDefs

namespace MetaMathlibExt.Complexity.NPComplete.ConjunctiveBooleanQuery

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

private theorem accepts_encoding (i : ConjunctiveBooleanQueryInstance) :
    conjunctiveBooleanQueryDec (bitEncode i) = true ↔
      WellFormed i ∧ ConjunctiveBooleanQueryFeasible i := by
  simp [conjunctiveBooleanQueryDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : ConjunctiveBooleanQueryInstance)
    (h : ¬ WellFormed i) : conjunctiveBooleanQueryDec (bitEncode i) = false := by
  simp [conjunctiveBooleanQueryDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : conjunctiveBooleanQueryDec [true] = false := by
  have h : bitDecode (α := ConjunctiveBooleanQueryInstance) [true] = none := rfl
  simp [conjunctiveBooleanQueryDec, h]

/-- A term `(true, v)` is the variable `y_v`; a term `(false, c)` is the domain element `c`. -/
example : termValue (fun _ => 7) (true, 0) = 7 := rfl

example : termValue (fun _ => 7) (false, 1) = 1 := rfl

/-- Over `D = {0, 1}` with the unary relation `{1}`, the query `R(y₀)` holds with `y₀ = 1`. -/
example : conjunctiveBooleanQueryDec (bitEncode (2, [(1, [[1]])], 1, [(0, [(true, 0)])])) =
    true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, fun _ => 1, by decide, by decide⟩

/-- The query `R(0)` with the constant `0` is false. -/
example : ¬ ConjunctiveBooleanQueryFeasible (2, [(1, [[1]])], 0, [(0, [(false, 0)])]) := by
  rintro ⟨σ, -, h⟩
  simp [termValue] at h

/-- An atom with two arguments for a unary relation is malformed, so the instance is
rejected. -/
example : conjunctiveBooleanQueryDec
    (bitEncode (2, [(1, [[1]])], 1, [(0, [(true, 0), (true, 0)])])) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.ConjunctiveBooleanQuery
