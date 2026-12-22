/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.SubsetOrderStatisticVisibleRanks
public meta import CSLibExt.Algorithms.Lean.Probability.SubsetOrderStatisticVisibleRanks

open RankSlice
example : Reports 1 1 ({0,2,4} : Finset (Fin 5)) 2 := by unfold Reports; decide
example : ¬Reports 1 1 ({0,2,4} : Finset (Fin 5)) 0 := by unfold Reports; decide
