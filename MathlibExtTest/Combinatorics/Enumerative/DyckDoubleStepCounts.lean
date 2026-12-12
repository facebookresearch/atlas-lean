/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.DyckDoubleStepCounts

open MetaMathlibExt DyckStep

-- Across the 13 non-decreasing paths of semilength four there are 20 occurrences
-- of each double step; overlapping occurrences in a single run count separately.
example : nondecreasingDyckSubwordTotal [U, U] 4 = 20 ∧
    nondecreasingDyckSubwordTotal [D, D] 4 = 20 := by decide +kernel

example : dyckSubwordCount [U, U] [U, U, U, D, D, D] = 2 ∧
    dyckSubwordCount [D, D] [U, U, U, D, D, D] = 2 := by decide

-- In semilength one there is a path, but it has no pair of equal steps.
example : nondecreasingDyckSubwordTotal [U, U] 1 = 0 ∧
    nondecreasingDyckSubwordTotal [D, D] 1 = 0 := by decide +kernel
