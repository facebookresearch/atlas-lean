/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PooledMenuOutsideFit
import Mathlib.Tactic

/-! # A unique pooled menu calibration with a fixed outside option

Source: derived here. -/

namespace PooledMenuOutsideFitTest
open Finset

-- Menus {0,1},{0},{1} have totals 24,9,12. The observed counts on offered items
-- are (9,11),(5),(10), with outside counts 4,4,2. The two odds for item 0 disagree.
-- Nevertheless weights (2,3) with outside weight 1 exactly reproduce both pooled counts.
example : (9:ℝ)/4 ≠ 5/4 ∧ 24*(2:ℝ)/(1+2+3) + 9*2/(1+2) = 9+5 ∧
    24*(3:ℝ)/(1+2+3) + 12*3/(1+3) = 11+10 := by norm_num

end PooledMenuOutsideFitTest
