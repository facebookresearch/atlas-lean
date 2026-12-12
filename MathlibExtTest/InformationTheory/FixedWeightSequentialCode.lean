/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.FixedWeightSequentialCode

-- Selecting two positions out of four gives mass one sixth, also for nonadjacent positions.
example := (InformationTheory.fixed_weight_sequential_code [true, false, true, false]).trans
  (by norm_num [Nat.choose] : 1 / (([true, false, true, false].length.choose
    ([true, false, true, false].count true) : ℕ) : ℝ) = 1 / 6)
