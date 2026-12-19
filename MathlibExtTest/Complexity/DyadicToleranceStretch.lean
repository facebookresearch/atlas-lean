/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DyadicToleranceStretch
import Mathlib.Tactic

-- Count passing tolerance tickets at integer gaps. On two grids,
-- double ratios between gap one and a comparison gap are independent
-- of both missing pass totals. The successor bin agrees at two
-- different tolerances, whereas the gap-four bin separates.
example :
    let keep := fun (n d : ℕ) => n^d-1
    let num := fun n d => keep n (2*d)*keep n 1*n
    let den := fun n d => keep n d*keep n 2*n^d
    num 2 2*den 3 2=num 3 2*den 2 2 ∧ num 2 4*den 3 4≠num 3 4*den 2 4 := by decide
