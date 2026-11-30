/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumNumberOfSatisfiableFormulasDefs

namespace MetaMathlibExt.Complexity.NPComplete.MinimumNumberOfSatisfiableFormulas

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : MinimumNumberOfSatisfiableFormulasInstance) : List Bool := bitEncode i

private theorem accepts_encoding (i : MinimumNumberOfSatisfiableFormulasInstance) :
    minimumNumberOfSatisfiableFormulasDec (bitEncode i) = true ↔
      WellFormed i ∧ MinimumNumberOfSatisfiableFormulasFeasible i := by
  simp [minimumNumberOfSatisfiableFormulasDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : MinimumNumberOfSatisfiableFormulasInstance)
    (h : ¬ WellFormed i) : minimumNumberOfSatisfiableFormulasDec (bitEncode i) = false := by
  simp [minimumNumberOfSatisfiableFormulasDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : minimumNumberOfSatisfiableFormulasDec [true] = false := by
  have h : bitDecode (α := MinimumNumberOfSatisfiableFormulasInstance) [true] = none := rfl
  simp [minimumNumberOfSatisfiableFormulasDec, h]

open Cslib.Logic.LegacyPL

/-- The formulas `x₀` and `¬x₀`: every assignment satisfies exactly one, within `K = 1`. -/
example : minimumNumberOfSatisfiableFormulasDec (enc (1, [[[(0, true)]], [[(0, false)]]], 1)) =
    true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, [true], rfl, by
    unfold CNF.Satisfies CNFClause.Satisfies CNFLiteral.Satisfies
    simp only
    decide⟩

/-- A clause of four literals is malformed, so the instance is rejected. -/
example : minimumNumberOfSatisfiableFormulasDec
    (enc (1, [[[(0, true), (0, true), (0, true), (0, true)]]], 1)) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.MinimumNumberOfSatisfiableFormulas
