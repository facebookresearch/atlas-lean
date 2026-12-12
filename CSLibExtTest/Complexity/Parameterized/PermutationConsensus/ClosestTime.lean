/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Parameterized.PermutationConsensus.ClosestTime
public meta import CSLibExt.Complexity.Parameterized.PermutationConsensus

/-! # Raw-input regressions for the closest-permutation specification -/

namespace Cslib.Complexity.PermutationConsensus

open MetaMathlibExt.BitstringEncoding

private def yesZero : List Bool := bitEncode (([[]],0) : Instance)
private def noRows : List Bool := bitEncode (([],0) : Instance)
private def repeatedLabel : List Bool := bitEncode (([[1,1]],1) : Instance)
private def mixedDegree : List Bool := bitEncode (([[1],[]],1) : Instance)
private def twoRows (d : ℕ) : List Bool := bitEncode (([[1,2],[2,1]],d) : Instance)
private def threeRows (d : ℕ) : List Bool := bitEncode (([[1,2,3],[2,3,1],[3,1,2]],d) : Instance)
private def noncanonicalTwo : List Bool := delimit (bitEncode ([[]] : List (List ℕ))) ++ [false]

example : bitDecode (α := Instance) noncanonicalTwo = some ([[]],2) := by decide
example : noncanonicalTwo ≠ bitEncode (([[]],2) : Instance) := by decide

example : language (.moves .swap) .closest none yesZero = true := by decide
example : language (.moves .shortBlock) .closest none yesZero = true := by decide
example : language (.moves .blockInterchange) .closest none yesZero = true := by decide
example : language (.moves .blockInterchange) .closest none noncanonicalTwo = true := by decide

example : language (.moves .swap) .closest none noRows = false := by decide
example : language (.moves .shortBlock) .closest none repeatedLabel = false := by decide
example : language (.moves .blockInterchange) .closest none mixedDegree = false := by decide
example : language (.moves .blockInterchange) .closest none [true] = false := by decide

#guard language (.moves .swap) .closest none (twoRows 0) == false
#guard language (.moves .swap) .closest none (twoRows 1) == true
#guard language (.moves .shortBlock) .closest none (threeRows 0) == false
#guard language (.moves .shortBlock) .closest none (threeRows 1) == true
#guard language (.moves .blockInterchange) .closest none (threeRows 1) == true

end Cslib.Complexity.PermutationConsensus
