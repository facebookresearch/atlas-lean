/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.KD45SatisfiabilityDefs

namespace MetaMathlibExt.Complexity.NPComplete.KD45Satisfiability

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open Cslib.Modal
open ModalLogicS5Satisfiability (ModalLogicS5SatisfiabilityInstance WellFormed)

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : ModalLogicS5SatisfiabilityInstance) : List Bool := bitEncode i

private theorem accepts_encoding (i : ModalLogicS5SatisfiabilityInstance) :
    kd45SatisfiabilityDec (bitEncode i) = true ↔
      WellFormed i ∧ KD45SatisfiabilityFeasible i := by
  simp [kd45SatisfiabilityDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : ModalLogicS5SatisfiabilityInstance)
    (h : ¬ WellFormed i) : kd45SatisfiabilityDec (bitEncode i) = false := by
  simp [kd45SatisfiabilityDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : kd45SatisfiabilityDec [true] = false := by
  have h : bitDecode (α := ModalLogicS5SatisfiabilityInstance) [true] = none := rfl
  simp [kd45SatisfiabilityDec, h]

/-- The total relation on one world is serial, transitive and Euclidean: the formulas are read
with the S5 module's reader, and `□u₀` holds where `u₀` holds everywhere. -/
example : kd45SatisfiabilityDec (enc (1, [3, 2])) = true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, _, rfl, Unit,
    ⟨⟨()⟩, fun _ _ => True, fun _ _ => True⟩, (), ⟨fun _ => ⟨(), trivial⟩⟩,
    ⟨fun _ _ _ _ _ => trivial⟩, ⟨fun _ _ => trivial⟩, by simp [KripkeModel.Satisfies]⟩

/-- A connective without its operand does not parse, so the instance is rejected. -/
example : kd45SatisfiabilityDec (enc (1, [2])) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.KD45Satisfiability
