/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaximumKSatisfiabilityDefs

namespace MetaMathlibExt.Complexity.NPComplete.MaximumKSatisfiability

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MaxSat (MaxSatInstance MaxSatFeasible)
open Cslib.Logic.LegacyPL

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : MaxSatInstance) : List Bool := bitEncode i

private theorem accepts_encoding (k : ℕ) (i : MaxSatInstance) :
    maximumKSatisfiabilityDec k (bitEncode i) = true ↔ WellFormed k i ∧ MaxSatFeasible i := by
  simp [maximumKSatisfiabilityDec, bitDecode_bitEncode]

private theorem rejects_malformed (k : ℕ) (i : MaxSatInstance) (h : ¬ WellFormed k i) :
    maximumKSatisfiabilityDec k (bitEncode i) = false := by
  simp [maximumKSatisfiabilityDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : maximumKSatisfiabilityDec 2 [true] = false := by
  have h : bitDecode (α := MaxSatInstance) [true] = none := rfl
  simp [maximumKSatisfiabilityDec, h]

/-- With `k = 2`: `x₀` and `¬x₀`, one clause satisfiable (`K = 1`). -/
example : maximumKSatisfiabilityDec 2 (enc (1, [[(0, true)], [(0, false)]], 1)) = true :=
  (accepts_encoding 2 _).2 ⟨by unfold WellFormed MaxSat.WellFormed; decide, [true], rfl,
    [[(0, true)]], by decide, by decide, by unfold CNFClause.Satisfies CNFLiteral.Satisfies; decide⟩

/-- A clause longer than `k`, and a bound `K = 0`, are malformed; the instances are
rejected. -/
example : maximumKSatisfiabilityDec 1 (enc (2, [[(0, true), (1, true)]], 1)) = false :=
  rejects_malformed 1 _ (by unfold WellFormed MaxSat.WellFormed; decide)

example : maximumKSatisfiabilityDec 2 (enc (1, [[(0, true)]], 0)) = false :=
  rejects_malformed 2 _ (by unfold WellFormed MaxSat.WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.MaximumKSatisfiability
