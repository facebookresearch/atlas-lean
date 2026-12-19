/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.IncompleteCohortChangeBounds
import Mathlib.Tactic.NormNum

/-!
# Tests for the sharp endpoint bounds of a risk change

The page's exercise: counts `(100, 80, 8)` followed by `(100, 50, 3)`. The least risk change is
`3/100 - 28/100 = -1/4` and the greatest is `53/100 - 8/100 = 9/20`.
-/

namespace DomainsTest.Biology.Epidemiology.IncompleteCohortChangeBounds

open MathlibExt.Biology.Epidemiology.IncompleteCohorts

example : ((3 : ℕ) : ℝ) / (100 : ℕ) - ((8 + (100 - 80) : ℕ) : ℝ) / (100 : ℕ) = -1 / 4 := by
  norm_num

example : (((3 + (100 - 50) : ℕ) : ℝ) / (100 : ℕ) - ((8 : ℕ) : ℝ) / (100 : ℕ)) = 9 / 20 := by
  norm_num

example := (isLeast_isGreatest_riskChange 100 80 8 100 50 3 (by norm_num) (by norm_num)).1

example := (isLeast_isGreatest_riskChange 100 80 8 100 50 3 (by norm_num) (by norm_num)).2

end DomainsTest.Biology.Epidemiology.IncompleteCohortChangeBounds
