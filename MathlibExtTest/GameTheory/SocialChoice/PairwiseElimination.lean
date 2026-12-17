/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.PairwiseElimination

open MathlibExt.GameTheory.SocialChoice
open PairwiseElimination

-- The same pair of candidates, in either agenda order, selects the majority winner.
example : survivor CondorcetCycle.condorcetProfile 1 [0] = 0 := by
  simp [survivor, CondorcetCycle.condorcet_maj01]

example : survivor CondorcetCycle.condorcetProfile 0 [1] = 0 := by
  simp [survivor, CondorcetCycle.condorcet_nmaj10]

#check exists_unanimously_dominated_survivor
