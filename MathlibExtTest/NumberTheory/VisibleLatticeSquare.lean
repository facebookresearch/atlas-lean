/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.VisibleLatticeSquare

open MathlibExt.NumberTheory

example : visibleSquareCount 3 = 7 := by unfold visibleSquareCount; decide +kernel

#print axioms visibleSquareCount_eq_sum
#print axioms tendsto_visibleSquareCount
