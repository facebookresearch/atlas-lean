/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.QuadraticEquationsOverGF2Defs

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticEquationsOverGF2

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open AlgebraicEquationsOverGF2 (AlgebraicEquationsOverGF2Instance
  AlgebraicEquationsOverGF2Feasible poly term var)

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : AlgebraicEquationsOverGF2Instance) : List Bool := bitEncode i

private theorem accepts_encoding (i : AlgebraicEquationsOverGF2Instance) :
    quadraticEquationsOverGF2Dec (bitEncode i) = true ↔
      WellFormed i ∧ AlgebraicEquationsOverGF2Feasible i := by
  simp [quadraticEquationsOverGF2Dec, bitDecode_bitEncode]

private theorem rejects_malformed (i : AlgebraicEquationsOverGF2Instance)
    (h : ¬ WellFormed i) : quadraticEquationsOverGF2Dec (bitEncode i) = false := by
  simp [quadraticEquationsOverGF2Dec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : quadraticEquationsOverGF2Dec [true] = false := by
  have h : bitDecode (α := AlgebraicEquationsOverGF2Instance) [true] = none := rfl
  simp [quadraticEquationsOverGF2Dec, h]

/-- The equation `x₀x₁ = 0` is solved by `x₀ = 0`. -/
example : quadraticEquationsOverGF2Dec (enc (2, [[[0, 1]]])) = true := by
  refine (accepts_encoding _).2 ⟨by
    unfold WellFormed AlgebraicEquationsOverGF2.WellFormed; decide, fun _ => 0, ?_⟩
  simp [poly, term, var]

/-- A term in three variables is a well-formed algebraic equation but not a quadratic one, so
the instance is rejected. -/
example : AlgebraicEquationsOverGF2.WellFormed (3, [[[0, 1, 2]]]) := by
  unfold AlgebraicEquationsOverGF2.WellFormed; decide

example : quadraticEquationsOverGF2Dec (enc (3, [[[0, 1, 2]]])) = false :=
  rejects_malformed _ (by unfold WellFormed AlgebraicEquationsOverGF2.WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.QuadraticEquationsOverGF2
