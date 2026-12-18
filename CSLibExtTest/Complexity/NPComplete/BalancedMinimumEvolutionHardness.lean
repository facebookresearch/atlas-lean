/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BalancedMinimumEvolutionHardness
import CSLibExt.Complexity.NPComplete.BalancedMinimumEvolution.Reduction
import CSLibExt.Complexity.NPComplete.BalancedMinimumEvolution.Machine

/-!
# Tests for the 3-COLOR to BALANCED MINIMUM EVOLUTION reduction

This test module checks:
- the type of the proved reduction `col3Dec_polyManyOneRed_balancedMinimumEvolution` and
  `isPolyTime_reduceBME`;
- the exact bitstring encoding of `noBME` and its decoding on malformed input (`[true]`) and
  graphs with out-of-range edge endpoints (`encodeE 1 [(0, 1)]`);
- the matrix cell entries `bmeCell` on the empty graph `(0, [])` and on a graph with one edge and
  a self-loop `(2, [(0, 1), (0, 0)])`;
- that `reduceBME (encodeE 0 [])` decodes to `bmeOfGraph 0 []`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BalancedMinimumEvolution

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed col3Dec balancedMinimumEvolutionDec :=
  col3Dec_polyManyOneRed_balancedMinimumEvolution

example : Cslib.Complexity.IsPolyTime reduceBME :=
  isPolyTime_reduceBME

example : bitEncode noBME = [false, false, false, true] :=
  bitEncode_noBME

example : reduceBME [true] = [false, false, false, true] := rfl

example : bitDecode (α := BalancedMinimumEvolutionInstance) (reduceBME [true]) = some noBME := by
  rw [show reduceBME [true] = bitEncode noBME from rfl, bitDecode_bitEncode]

example : reduceBME (encodeE 1 [(0, 1)]) = bitEncode noBME := by
  simp [reduceBME, decodeE_encodeE]

example : bmeCell 0 [] 0 1 = (1, 1) := by decide

example : bmeCell 0 [] 0 0 = (0, 1) := by decide

example : bmeCell 0 [] 0 3 = (0, 1) := by decide

example : bmeCell 2 [(0, 1), (0, 0)] 0 1 = (1, 1) := by decide

example : bmeCell 2 [(0, 1), (0, 0)] 1 0 = (1, 1) := by decide

example : bmeCell 2 [(0, 1), (0, 0)] 0 0 = (0, 1) := by decide

example : bmeCell 2 [(0, 1), (0, 0)] 2 4 = (1, 1) := by decide

example : bmeCell 2 [(0, 1), (0, 0)] 0 2 = (0, 1) := by decide

example : bitDecode (α := BalancedMinimumEvolutionInstance) (reduceBME (encodeE 0 [])) =
    some (bmeOfGraph 0 []) := by
  simp [reduceBME, decodeE_encodeE]

end MetaMathlibExt.Complexity.NPComplete.BalancedMinimumEvolution
