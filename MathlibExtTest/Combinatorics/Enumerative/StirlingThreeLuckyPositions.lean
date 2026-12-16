/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.StirlingLuckyPairs

open MetaMathlibExt

-- The smallest even order in the domain, with an independently computed witness.
example : stirlingLuckySet (n := 4) ![3, 3, 1, 4, 4, 2, 2, 1] = {1, 3, 6} := by decide +kernel

example : IsAdmissibleLuckySet 4 {1, 3, 6} :=
  (isAdmissibleLuckySet_one_pred_two_mul_sub_two_iff 4 (by decide)).mpr (by decide)

-- At the next odd order the same pattern is impossible.
example : ¬ IsAdmissibleLuckySet 5 {1, 4, 8} := fun h =>
  (by decide : ¬ Even 5) ((isAdmissibleLuckySet_one_pred_two_mul_sub_two_iff 5 (by decide)).mp h)

-- This odd-order witness lies outside the theorem's domain.
example : stirlingLuckySet (n := 3) ![1, 3, 3, 2, 2, 1] = {1, 2, 4} := by decide +kernel
