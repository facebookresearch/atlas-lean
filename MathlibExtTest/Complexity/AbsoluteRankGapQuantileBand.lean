/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AbsoluteRankGapQuantileBand
import Mathlib.Tactic

-- Compute the two discordant reference cells in each mode. Matching
-- these two and their complement matches the entire per-slot increment
-- law, not just the extremal histogram. These quantile pairs are not
-- reflections: only the first uses fully independent references in mode 2.
example :
    let cells := fun (x y r : ℚ) =>
      (r*x*(1-y),r*(1-x)*y+(1-r)*(y-x),r*(x*y+(1-x)*(1-y))+(1-r)*(1-y+x))
    cells (1/4) (1/2) 0=cells (3/8) (5/8) 0 ∧
      cells (1/4) (1/2) 1=cells (3/8) (5/8) (8/9) ∧
        cells (1/4) (1/2) 1≠cells (3/8) (5/8) 1 := by norm_num
