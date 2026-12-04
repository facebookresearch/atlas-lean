/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.VetoManipulationHardnessMap
public meta import CSLibExt.Computability.Complexity.Karp.VetoManipulationHardnessMap

/-! # PARTITION-to-veto map: executable checks and consumer shapes -/

@[expose] public section

open Cslib.Complexity.Karp.VetoManipulation
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.BinaryNatEncoding Computability

/-- The instance type of the three-candidate manipulation problems. -/
abbrev Inst := List (List ℕ × ℕ) × List ℕ × ℕ

-- The map evaluates on concrete encodings, including zero weights and an odd sum. The base
-- streaming and SUBSET-SUM definitions are not exposed to the kernel here, so these run the
-- compiled code with `#guard`.
#guard vetoMap (bitEncode ([1, 2, 3] : List ℕ)) ==
    bitEncode (([([1, 2, 0], 6), ([0, 2, 1], 1), ([0, 1, 2], 1)], [2, 4, 6], 0) : Inst)

#guard vetoMap (bitEncode ([0, 5, 0] : List ℕ)) ==
    bitEncode (([([1, 2, 0], 5), ([0, 2, 1], 1), ([0, 1, 2], 1)], [0, 10, 0], 0) : Inst)

#guard vetoMap (bitEncode ([] : List ℕ)) ==
    bitEncode (([([1, 2, 0], 0), ([0, 2, 1], 1), ([0, 1, 2], 1)], [], 0) : Inst)

-- A false-ended payload is not a canonical encoding, but the generic decoder reads it, here as
-- `5`; the map follows the decoder's value.
#guard bitDecode (α := List ℕ) (delimit [true, false]) == some [5]
#guard vetoMap (delimit [true, false]) ==
    bitEncode (([([1, 2, 0], 5), ([0, 2, 1], 1), ([0, 1, 2], 1)], [10], 0) : Inst)

-- An undecodable string (an unterminated frame) goes to the fixed instance.
#guard vetoMap [true] ==
    bitEncode (([([1, 2, 0], 1), ([0, 2, 1], 1), ([0, 1, 2], 1)], [], 0) : Inst)

-- The general statements, as a consumer uses them.
example (as : List ℕ) : vetoMap (bitEncode as) =
    bitEncode (([([1, 2, 0], as.sum), ([0, 2, 1], 1), ([0, 1, 2], 1)], as.map (2 * ·), 0) :
      Inst) :=
  vetoMap_bitEncode as

example (x : List Bool) (h : bitDecode (α := List ℕ) x = none) :
    vetoMap x = bitEncode (([([1, 2, 0], 1), ([0, 2, 1], 1), ([0, 1, 2], 1)], [], 0) : Inst) :=
  vetoMap_of_bitDecode_none h

example : MetaMathlibExt.ComplexityTheory.IsPolyTime vetoMap := isPolyTime_vetoMap

example : MetaMathlibExt.ComplexityTheory.IsPolyTime vetoFrame := isPolyTime_vetoFrame

#print axioms isPolyTime_vetoMap
#print axioms vetoMap_bitEncode
#print axioms vetoMap_of_bitDecode_some
#print axioms vetoMap_of_bitDecode_none
#print axioms vetoFrame_encodeSS

end
