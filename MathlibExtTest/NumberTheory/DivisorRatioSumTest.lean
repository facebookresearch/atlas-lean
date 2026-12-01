/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DivisorRatioSum

open MathlibExt.NumberTheory MathlibExt.NumberTheory.DivisorRatioSumErdosProblem673Wanted

-- The singleton divisor list supplies no ratio.
example : divisorRatioSum 1 = 0 := by
  rw [divisorRatioSum_eq_of_sorted (l := [1]) (by decide) (by decide)]
  norm_num [List.zip]

-- The consecutive ratios for 6 are 1/2, 2/3, and 3/6.
example : divisorRatioSum 6 = 5 / 3 := by
  rw [divisorRatioSum_eq_of_sorted (l := [1, 2, 3, 6]) (by decide) (by decide)]
  norm_num [List.zip]

example : divisorRatioSumTendsToInfinityAlmostAll :=
  divisorRatioSumTendsToInfinityAlmostAll_holds
