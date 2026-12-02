/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OeisConjecturesLatticeCountLeThree

open MathlibExt.NumberTheory.OeisConjecturesWanted

-- Direct enumeration at the three branch boundaries, independent of the formula.
example : latticeCountLe 3 1 1 = 7 := by decide
example : latticeCountLe 3 1 2 = 19 := by decide
example : latticeCountLe 3 1 3 = 27 := by decide

-- The formula applies also in the first branch and to the degenerate cube.
example : latticeCountLe 3 2 1 = 7 := by
  have h := latticeCountLe_three 2 1
  norm_num at h
  omega

example : latticeCountLe 3 0 0 = 1 := by
  have h := latticeCountLe_three 0 0
  norm_num at h
  omega
