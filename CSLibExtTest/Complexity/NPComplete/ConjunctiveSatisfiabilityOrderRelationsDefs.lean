/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConjunctiveSatisfiabilityOrderRelationsDefs

namespace MetaMathlibExt.Complexity.NPComplete.ConjunctiveSatisfiabilityOrderRelations

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open ConjunctiveSatisfiabilityFunctionsInequalities

private theorem accepts_encoding (i : ConjunctiveSatisfiabilityInstance) :
    orderRelationsDec (bitEncode i) = true ↔
      WellFormed i ∧ ConjunctiveSatisfiabilityFeasible i := by
  simp [orderRelationsDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : ConjunctiveSatisfiabilityInstance)
    (h : ¬ WellFormed i) : orderRelationsDec (bitEncode i) = false := by
  simp [orderRelationsDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : orderRelationsDec [true] = false := by
  have h : bitDecode (α := ConjunctiveSatisfiabilityInstance) [true] = none := rfl
  simp [orderRelationsDec, h]

/-- `x₀ ≤ 1` uses Garey and Johnson's term shapes and `≤`; it holds with `x₀ = 0`. -/
example : orderRelationsDec
    (bitEncode (([(0, (0, 0), []), (1, (1, 0), [])], [(0, 0, 1)]) :
      ConjunctiveSatisfiabilityInstance)) = true :=
  (accepts_encoding _).2 ⟨by
    unfold WellFormed ConjunctiveSatisfiabilityFunctionsInequalities.WellFormed IsGJTermNode
    decide, fun _ => 0, fun _ _ => 0, by simp [LiteralHolds, termValues, nodeValue]⟩

/-- A constant node other than `0` or `1` is not one of Garey and Johnson's shapes. -/
example : ¬ IsGJTermNode [] (1, (2, 0), []) := by unfold IsGJTermNode; decide

/-- Equality (`2`) is allowed in the general problem but not here, so the instance is
rejected. -/
example : orderRelationsDec
    (bitEncode (([(0, (0, 0), []), (1, (1, 0), [])], [(2, 0, 1)]) :
      ConjunctiveSatisfiabilityInstance)) = false :=
  rejects_malformed _ (by
    unfold WellFormed ConjunctiveSatisfiabilityFunctionsInequalities.WellFormed IsGJTermNode
    decide)

end MetaMathlibExt.Complexity.NPComplete.ConjunctiveSatisfiabilityOrderRelations
