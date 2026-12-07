/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.StringMatching.BordersAndPeriods
meta import CSLibExt.Algorithms.Lean.StringMatching.BordersAndPeriods

/-! # Tests for borders, periods, and KMP failure chains -/

open Cslib.Algorithms.Lean.StringMatching

private def alternating : List Nat := [0, 1, 0, 1, 0, 1]

-- Compute all proper borders directly by testing suffixes, and check the chain separately.
#guard ((List.range 6).reverse.filter fun k ↦ (alternating.take k).isSuffixOf alternating) ==
  [4, 2, 0]
#guard borderChain (Array.mkPrefixTable alternating.toArray) 6 == [4, 2, 0]
#guard borderChain (Array.mkPrefixTable alternating.toArray) 0 == []
#guard borderChain (Array.mkPrefixTable (#[] : Array Nat)) 0 == []

-- Among the positive shifts up to the length, precisely the even ones are periods.
example : alternating.HasPeriod 2 ∧ alternating.HasPeriod 4 ∧ alternating.HasPeriod 6 ∧
    ¬ alternating.HasPeriod 1 ∧ ¬ alternating.HasPeriod 3 ∧ ¬ alternating.HasPeriod 5 := by
  unfold List.HasPeriod
  decide

-- The first entry cannot extend a proper border of the empty prefix.
#guard ((Array.mkPrefixTable (#[(0 : Nat)])).toArray[0]?).map Prod.snd == some 0

-- The last symbol of `aabc` extends none of the proper borders of `aab`.
private def noExtension : List Nat := [0, 0, 1, 2]

#guard ((borderChain (Array.mkPrefixTable noExtension.toArray) 3).filter fun k ↦
  noExtension[k]? == noExtension[3]?) == []
#guard ((Array.mkPrefixTable noExtension.toArray).toArray[3]?).map Prod.snd == some 0

-- In `aabaaa`, the border `aa` of `aabaa` would need `b`; the border `a` extends to `aa`.
private def fallback : List Nat := [0, 0, 1, 0, 0, 0]

#guard borderChain (Array.mkPrefixTable fallback.toArray) 5 == [2, 1, 0]
#guard ((borderChain (Array.mkPrefixTable fallback.toArray) 5).filter fun k ↦
  fallback[k]? == fallback[5]?) == [1, 0]
#guard ((Array.mkPrefixTable fallback.toArray).toArray[5]?).map Prod.snd == some 2

-- A client can turn a directly verified proper border into a period.
example : alternating.HasPeriod 2 :=
  ((borders_and_periods alternating).1 4 (by decide)).mp (by decide)
