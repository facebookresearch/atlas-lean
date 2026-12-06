/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.AdditionalKeyDefs

namespace MetaMathlibExt.Complexity.NPComplete.AdditionalKey

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.PrimeAttributeName (attrs)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : AdditionalKeyInstance) :
    additionalKeyDec (bitEncode i) = true ↔ WellFormed i ∧ AdditionalKeyFeasible i := by
  simp [additionalKeyDec, bitDecode_bitEncode]

/-- `IsKey` is the key of a scheme from CSLibExt's normal forms, with the clauses of the source:
`R' ⊆ R`, `(R', R) ∈ F*`, and no proper subset of `R'` with that property. -/
example {n : ℕ} (F : Finset (Cslib.Databases.FD (Fin n))) (R R' : Finset (Fin n)) :
    IsKey F R R' ↔ R' ⊆ R ∧ Cslib.Databases.Derives F ⟨R', R⟩ ∧
      ∀ R'' ⊂ R', ¬ Cslib.Databases.Derives F ⟨R'', R⟩ :=
  Iff.rfl

/-- `attrs` reads a list of names as a set of attributes, ignoring names out of range. -/
example : attrs 3 [0, 2, 5] = {0, 2} := by decide

/-- With the dependency `0 → 1`, the key `{0}` of `{0, 1}` is not among the given keys. -/
example :
    additionalKeyDec (bitEncode ((2, [([0], [1])], [0, 1], []) : AdditionalKeyInstance)) =
      true :=
  (dec_bitEncode _).2 (by unfold WellFormed AdditionalKeyFeasible IsKey; decide)

/-- `{0}` is the only key of `{0, 1}` under `0 → 1`, so once it is given there is no other. -/
example :
    WellFormed ((2, [([0], [1])], [0, 1], [[0]]) : AdditionalKeyInstance) ∧
      additionalKeyDec (bitEncode ((2, [([0], [1])], [0, 1], [[0]]) : AdditionalKeyInstance)) =
        false := by
  have h : ¬ (WellFormed ((2, [([0], [1])], [0, 1], [[0]]) : AdditionalKeyInstance) ∧
      AdditionalKeyFeasible ((2, [([0], [1])], [0, 1], [[0]]) : AdditionalKeyInstance)) := by
    unfold WellFormed AdditionalKeyFeasible IsKey; decide
  have hw : WellFormed ((2, [([0], [1])], [0, 1], [[0]]) : AdditionalKeyInstance) := by
    unfold WellFormed IsKey; decide
  exact ⟨hw, by simpa [additionalKeyDec, bitDecode_bitEncode] using h⟩

/-- A given "key" `{1}` that is not a key is malformed, although the key `{0}` is still new. -/
example :
    AdditionalKeyFeasible ((2, [([0], [1])], [0, 1], [[1]]) : AdditionalKeyInstance) ∧
      additionalKeyDec (bitEncode ((2, [([0], [1])], [0, 1], [[1]]) : AdditionalKeyInstance)) =
        false := by
  have hw : ¬ WellFormed ((2, [([0], [1])], [0, 1], [[1]]) : AdditionalKeyInstance) := by
    unfold WellFormed IsKey; decide
  exact ⟨by unfold AdditionalKeyFeasible; decide,
    by simp [additionalKeyDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : additionalKeyDec [true] = false := by
  have h : bitDecode (α := AdditionalKeyInstance) [true] = none := rfl
  simp [additionalKeyDec, h]

end MetaMathlibExt.Complexity.NPComplete.AdditionalKey
