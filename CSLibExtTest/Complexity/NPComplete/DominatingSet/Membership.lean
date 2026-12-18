/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DominatingSet.Membership

/-! # Tests for DOMINATING SET belonging to NP -/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSet

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

-- The statement, with its exact type.
example : dominatingSetDec ∈ Cslib.Complexity.NP :=
  dominatingSet_mem_NP

example (x : List Bool) : dominatingSetDec x = true ↔
    ∃ w : List Bool, w.length ≤ GraphColoring.Verification.witnessBound.eval x.length ∧
      Verification.dsCheck x w = true :=
  Verification.dominatingSetDec_iff x

example (n : ℕ) : GraphColoring.Verification.witnessBound.eval n = 15 * (n + 1) ^ 2 :=
  GraphColoring.Verification.eval_witnessBound n

/-- The path `0 - 1 - 2` with the bound `1`: the middle vertex dominates the path, and the
certificate gives every endpoint the color `1`. -/
example : Verification.ok 3 1 [(0, 1), (1, 2)] [(1, 1), (1, 1)] = true := by decide

/-- With the bound `0` the same certificate fails the count. -/
example : Verification.ok 3 0 [(0, 1), (1, 2)] [(1, 1), (1, 1)] = false := by decide

/-- An isolated vertex counts against the bound: with a fourth vertex, isolated, the bound `1` is
too small for the same certificate. -/
example : Verification.ok 4 1 [(0, 1), (1, 2)] [(1, 1), (1, 1)] = false := by decide

/-- An endpoint colored by a vertex that is not colored by itself fails the check on one record:
here `0` has the color `1`, but `1` has the color `2`. -/
example : Verification.ok 3 1 [(0, 1), (1, 2)] [(1, 2), (2, 2)] = false := by decide

/-- A loop is rejected. -/
example : Verification.ok 1 1 [(0, 0)] [(0, 0)] = false := by decide

/-- A repeated edge is rejected, even with colors that would pass on one copy. -/
example : Verification.ok 2 1 [(0, 1), (0, 1)] [(1, 1), (1, 1)] = false := by decide

/-- A reversed edge is rejected, even with colors that would pass on one copy. -/
example : Verification.ok 2 1 [(0, 1), (1, 0)] [(1, 1), (1, 1)] = false := by decide

/-- The passing certificate above, on the bit-string encodings. -/
example : Verification.dsCheck (bitEncode ((3, [(0, 1), (1, 2)], 1) : DominatingSetInstance))
    (bitEncode ([(1, 1), (1, 1)] : List (ℕ × ℕ))) = true := by
  simp only [Verification.dsCheck, bitDecode_bitEncode]
  decide

/-- The path `0 - 1 - 2` is a yes-instance with the bound `1`, by soundness of the check. -/
example :
    dominatingSetDec (bitEncode ((3, [(0, 1), (1, 2)], 1) : DominatingSetInstance)) = true := by
  have h := Verification.sound (n := 3) (K := 1) (es := [(0, 1), (1, 2)])
    (cs := [(1, 1), (1, 1)]) (by decide)
  simp [dominatingSetDec, bitDecode_bitEncode, h]

end MetaMathlibExt.Complexity.NPComplete.DominatingSet
