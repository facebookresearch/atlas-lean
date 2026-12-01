/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ModalLogicS5SatisfiabilityDefs

namespace MetaMathlibExt.Complexity.NPComplete.ModalLogicS5Satisfiability

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : ModalLogicS5SatisfiabilityInstance) : List Bool := bitEncode i

private theorem accepts_encoding (i : ModalLogicS5SatisfiabilityInstance) :
    modalLogicS5SatisfiabilityDec (bitEncode i) = true ↔
      WellFormed i ∧ ModalLogicS5SatisfiabilityFeasible i := by
  simp [modalLogicS5SatisfiabilityDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : ModalLogicS5SatisfiabilityInstance)
    (h : ¬ WellFormed i) : modalLogicS5SatisfiabilityDec (bitEncode i) = false := by
  simp [modalLogicS5SatisfiabilityDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : modalLogicS5SatisfiabilityDec [true] = false := by
  have h : bitDecode (α := ModalLogicS5SatisfiabilityInstance) [true] = none := rfl
  simp [modalLogicS5SatisfiabilityDec, h]

open Cslib.Modal

/-- The reader is postfix: `u₀ u₁ ∧` is `u₀ ∧ u₁`, `1` negates, `2` boxes, and `k + 3` is the
variable `uₖ`. -/
example : parse [3, 4, 0] [] = some (Formula.and (Formula.atom 0) (Formula.atom 1)) := rfl

example : parse [3, 1] [] = some (Formula.neg (Formula.atom 0)) := rfl

example : parse [3, 2] [] = some (Formula.box (Formula.atom 0)) := rfl

/-- A connective without its operands, two formulas left over, and the empty list do not
parse. -/
example : parse [0] [] = none ∧ parse [3, 3] [] = none ∧ parse [] [] = none := ⟨rfl, rfl, rfl⟩

/-- The variable `u₀` is true at the one world of a model whose relation is total. -/
example : modalLogicS5SatisfiabilityDec (enc (1, [3])) = true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, _, rfl, Unit,
    ⟨⟨()⟩, fun _ _ => True, fun _ _ => True⟩, (), ⟨fun _ => trivial, fun _ => trivial,
      fun _ _ => trivial⟩, by simp [KripkeModel.Satisfies]⟩

/-- A variable token beyond `n` is malformed, and so is a token list that does not parse. -/
example : modalLogicS5SatisfiabilityDec (enc (1, [4])) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

example : modalLogicS5SatisfiabilityDec (enc (1, [3, 3])) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.ModalLogicS5Satisfiability
