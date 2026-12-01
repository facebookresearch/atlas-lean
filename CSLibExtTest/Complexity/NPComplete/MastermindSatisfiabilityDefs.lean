/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MastermindSatisfiabilityDefs

namespace MetaMathlibExt.Complexity.NPComplete.MastermindSatisfiability

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : MastermindSatisfiabilityInstance) : List Bool := bitEncode i

private theorem accepts_encoding (i : MastermindSatisfiabilityInstance) :
    mastermindSatisfiabilityDec (bitEncode i) = true ↔
      WellFormed i ∧ MastermindSatisfiabilityFeasible i := by
  simp [mastermindSatisfiabilityDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : MastermindSatisfiabilityInstance)
    (h : ¬ WellFormed i) : mastermindSatisfiabilityDec (bitEncode i) = false := by
  simp [mastermindSatisfiabilityDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : mastermindSatisfiabilityDec [true] = false := by
  have h : bitDecode (α := MastermindSatisfiabilityInstance) [true] = none := rfl
  simp [mastermindSatisfiabilityDec, h]

/-- The score is `(black, white)`: guessing `(0, 1)` against the code `(1, 0)` gives no black
peg and two white pegs, and guessing `(0, 0)` gives one black peg and no white peg. -/
example : score [0, 1] (fun i : Fin 2 => (if i = 0 then 1 else 0 : Fin 2)) = (0, 2) := by
  unfold score blackPegs colorMatches; decide

example : score [0, 0] (fun i : Fin 2 => (if i = 0 then 1 else 0 : Fin 2)) = (1, 0) := by
  unfold score blackPegs colorMatches; decide

/-- The guess `(0)` scored `(1, 0)` is matched by the code `(0)`. -/
example : mastermindSatisfiabilityDec (enc (2, 1, [([0], 1, 0)])) = true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, fun _ => 0, by
    unfold score blackPegs colorMatches; decide⟩

/-- One color (`κ = 1`) is malformed, so the instance is rejected. -/
example : mastermindSatisfiabilityDec (enc (1, 1, [([0], 1, 0)])) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.MastermindSatisfiability
