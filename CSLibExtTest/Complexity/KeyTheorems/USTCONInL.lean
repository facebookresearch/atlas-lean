/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.USTCONInL

/-!
# Tests for undirected s-t connectivity in L

`ustconDec` accepts the encoding of the instance with two vertices joined by an edge, rejects
undecodable input, and lies in `LogSpace`.
-/

public section

namespace CSLibExtTest.Complexity.KeyTheorems.USTCONInL

open Cslib.Complexity.Classes
open MetaMathlibExt.Complexity.KeyTheorems.USTCONInL

/-- The path `0, 1` joins `0` to `1` in the graph on two vertices with the edge `(0, 1)`. -/
example : ustconDec (MetaMathlibExt.BitstringEncoding.bitEncode
    ((2, [(0, 1)], 0, 1) : ℕ × List (ℕ × ℕ) × ℕ × ℕ)) = true := by
  simp only [ustconDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by norm_num, by norm_num, [0, 1], by decide, by decide, by decide, by decide, ?_⟩
  intro j hj
  have hj0 : j = 0 := by simp only [List.length_cons, List.length_nil] at hj; omega
  subst hj0
  left
  simp

example : ustconDec ∈ LogSpace := ustcon_in_l

/-- A single bit is not the encoding of an instance, so it is rejected. -/
example : ustconDec [true] = false := rfl

#print axioms ustcon_in_l

end CSLibExtTest.Complexity.KeyTheorems.USTCONInL
