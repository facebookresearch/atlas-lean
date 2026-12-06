/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PredicateLogicWithoutNegationExistentialConstantsDefs

namespace MetaMathlibExt.Complexity.NPComplete.PredicateLogicWithoutNegationExistentialConstants

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open FirstOrder FirstOrder.Language

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : PredicateLogicInstance) : List Bool := bitEncode i

private theorem accepts_encoding (i : PredicateLogicInstance) :
    predicateLogicDec (bitEncode i) = true ↔
      WellFormed i ∧ PredicateLogicFeasible i := by
  simp [predicateLogicDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : PredicateLogicInstance)
    (h : ¬ WellFormed i) : predicateLogicDec (bitEncode i) = false := by
  simp [predicateLogicDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : predicateLogicDec [true] = false := by
  have h : bitDecode (α := PredicateLogicInstance) [true] = none := rfl
  simp [predicateLogicDec, h]

/-- Term codes: `0` and `1` are the constants; `j + 2` is the variable of the `(j + 1)`-th
enclosing quantifier, counted from the outermost, and is unbound outside it. -/
example : term 0 0 = some (const 0).term ∧ term 0 1 = some (const 1).term := ⟨rfl, rfl⟩

example : term 2 3 = some (Term.var (Sum.inr 1)) := rfl

example : term 1 3 = none := rfl

/-- Token codes: `0` is equality, `1` conjunction, `2` disjunction and `3` an existential
quantifier, read in prefix order; the whole list must spell one sentence. -/
example : (parse [(0, 0, 1)]).isSome = true := rfl

example : (parse [(1, 0, 0), (0, 0, 0), (0, 1, 1)]).isSome = true := rfl

example : (parse [(3, 0, 0), (0, 2, 2)]).isSome = true := rfl

/-- An unbound variable, a missing operand, and leftover tokens do not parse. -/
example : parse [(0, 2, 0)] = none ∧ parse [(1, 0, 0), (0, 0, 0)] = none ∧
    parse [(0, 0, 0), (0, 0, 0)] = none := ⟨rfl, rfl, rfl⟩

/-- `∃ x, x = x` holds in every nonempty structure. -/
example : predicateLogicDec (enc [(3, 0, 0), (0, 2, 2)]) = true := by
  refine (accepts_encoding _).2 ⟨by unfold WellFormed; decide, _, rfl, ?_⟩
  intro M v xs
  simp [BoundedFormula.realize_ex]

/-- A token list that does not spell a sentence is malformed, so it is rejected. -/
example : predicateLogicDec (enc [(0, 2, 0)]) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.PredicateLogicWithoutNegationExistentialConstants
