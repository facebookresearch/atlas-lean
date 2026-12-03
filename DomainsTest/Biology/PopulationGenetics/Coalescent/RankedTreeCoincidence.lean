/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCoincidence

open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries

-- Matching only the cherry counts of independent five-leaf draws gives 5/9, rather than
-- the shape coincidence probability 2/9. Four of the five shapes have two cherries.
set_option maxRecDepth 32768 in
example : mass 5 1 ^ 2 + mass 5 2 ^ 2 = 5 / 9 ∧
    coincidence 5 < mass 5 1 ^ 2 + mass 5 2 ^ 2 := by
  rw [coincidence_five, show mass 5 1 = 1 / 3 by decide +kernel,
    show mass 5 2 = 2 / 3 by decide +kernel]
  norm_num

-- The stopping event compares unordered ranked shapes, not the original leaf labels.
example : (((randomJoining 6).prod (randomJoining 6))
    {p : RankedHistory 6 × RankedHistory 6 | p.1.rankedTreeShape = p.2.rankedTreeShape}).toReal =
    16 / 225 := by
  rw [randomJoining_coincidence 5, coincidence_six]
  norm_num
