/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.VetoManipulationMembershipMap
public meta import CSLibExt.Computability.Complexity.Karp.VetoManipulationMembershipMap

/-! # Veto-to-MULTIPLE-KNAPSACK map and instance checker: executable checks and consumer shapes -/

@[expose] public section

open Cslib.Complexity.Karp.VetoManipulation Cslib.Complexity.Karp.ManipulationInstance
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.BinaryNatEncoding Computability

/-- The instance type of the three-candidate manipulation problems. -/
abbrev Inst := List (List ℕ × ℕ) × List ℕ × ℕ

/-- The MULTIPLE KNAPSACK instance type. -/
abbrev MK := List (ℕ × ℕ) × List ℕ × ℕ

-- The classifier reads every short payload as the decoder does, false-ended ones included.
#guard [[], [true], [false], [false, true], [true, false], [true, true], [false, false],
    [false, true, false], [true, false, true]].all fun l =>
  leafRes (l.foldl leafStep 0) == min (decodeNat l) 3

-- Validity: well-formed instances pass; a non-ranking vote, `p = 3`, a repeated entry, a short
-- ranking, and a truncated string fail.
#guard instanceValid (bitEncode (([([0, 1, 2], 3), ([2, 0, 1], 5)], [1, 4], 1) : Inst))
#guard instanceValid (bitEncode (([], [], 2) : Inst))
#guard !instanceValid (bitEncode (([([0, 1, 3], 3)], [1], 1) : Inst))
#guard !instanceValid (bitEncode (([([0, 1, 2], 3)], [1], 3) : Inst))
#guard !instanceValid (bitEncode (([([0, 0, 2], 3)], [1], 1) : Inst))
#guard !instanceValid (bitEncode (([([0, 1], 3)], [1], 1) : Inst))
#guard !instanceValid ((bitEncode (([([0, 1, 2], 3)], [1], 1) : Inst)).dropLast.dropLast)
#guard pClass (bitEncode (([([0, 1, 2], 3)], [1], 2) : Inst)) == 2

-- The map on a well-formed instance: `p = 1`, vetoes of `0`, `1`, `2` weigh `5`, `3`, `0`;
-- `W = 5`, `M = 5 + 5 + 0 + 1 = 11`.
#guard bitDecode (α := MK) (vetoMKMap
    (bitEncode (([([0, 1, 2], 0), ([2, 0, 1], 3), ([1, 2, 0], 5)], [1, 4], 1) : Inst))) ==
  some ([(1, 1), (4, 1), (3 + 1 + 11, 1), (3 + 1 + 22, 1)], [5 + 0 + 11, 5 + 5 + 22], 4)

-- A noncanonical weight payload is read with its decoded value (`[true, false]` is `5`).
#guard bitDecode (α := MK) (vetoMKMap
    (delimit (delimit (delimit (bitEncode ([1, 2, 0] : List ℕ)) ++ [true, false])) ++
      (delimit (bitEncode ([2] : List ℕ)) ++ []))) ==
  some ([(2, 1), (5 + 1 + 3, 1), (5 + 1 + 6, 1)], [2 + 0 + 3, 2 + 0 + 6], 3)

-- Target 2 has different low- and high-opponent totals (1 and 3). Swapping them changes
-- the capacities, even though both filler items still have the same values.
#guard bitDecode (α := MK) (vetoMKMap (bitEncode
    (([([1, 2, 0], 1), ([2, 0, 1], 3), ([0, 1, 2], 2)], [5], 2) : Inst))) ==
  some ([(5, 1), (13, 1), (23, 1)], [18, 26], 3)

-- Noncanonical payloads for both a manipulator weight and the preferred candidate: the
-- map must preserve the decoded instance, not necessarily its canonical encoding.
private def noncanonicalElection : List Bool :=
  delimit [] ++ delimit (delimit [true, false]) ++ [false]

#guard bitDecode (α := Inst) noncanonicalElection == some ([], [5], 2)
#guard bitDecode (α := MK) (vetoMKMap noncanonicalElection) ==
  some ([(5, 1), (7, 1), (13, 1)], [11, 17], 3)

-- The outer frames close, but the inner list of weights ends inside a frame.
#guard pClass [false, true, true, false, true] == 1
#guard bitDecode (α := Inst) [false, true, true, false, true] == none
#guard vetoMKMap [false, true, true, false, true] == bitEncode (([], [], 1) : MK)

-- Invalid inputs go to the fixed no-instance.
#guard vetoMKMap (bitEncode (([([0, 1, 3], 3)], [1], 1) : Inst)) ==
  bitEncode (([], [], 1) : MK)
#guard vetoMKMap [true] == bitEncode (([], [], 1) : MK)

-- The selector and the router on concrete strings.
#guard selectBranch (true :: (delimit [false, true] ++ [true])) == [false, true]
#guard selectBranch (false :: (delimit [false, true] ++ [true])) == [true]

-- The general statements, as a consumer uses them.
example : MetaMathlibExt.ComplexityTheory.IsPolyTime vetoMKMap := isPolyTime_vetoMKMap
example : MetaMathlibExt.ComplexityTheory.IsPolyTime instanceValid := isPolyTime_instanceValid

example (x : List Bool) :
    instanceValid x = true ↔ ∃ S T p, bitDecode (α := Inst) x = some (S, T, p) ∧
      (∀ v ∈ S, v.1.Perm [0, 1, 2]) ∧ p < 3 :=
  instanceValid_eq_true_iff x

example {x : List Bool}
    (h : ¬ ∃ S T p, bitDecode (α := Inst) x = some (S, T, p) ∧
      (∀ v ∈ S, v.1.Perm [0, 1, 2]) ∧ p < 3) :
    vetoMKMap x = bitEncode (([], [], 1) : MK) :=
  vetoMKMap_of_not_valid h

#print axioms isPolyTime_vetoMKMap
#print axioms vetoMKMap_of_valid
#print axioms vetoMKMap_of_not_valid
#print axioms isPolyTime_instanceValid
#print axioms instanceValid_eq_true_iff
#print axioms pClass_of_bitDecode
#print axioms polyIte

end
