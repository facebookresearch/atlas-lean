/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FoldedGapThresholdRegret
import Mathlib.Tactic

open InformationTheory

-- Testing only the endpoint shifts understates worst regret at threshold 5/8.
example :
    let L := fun d : ℝ => fun x : ℝ => (1-(1/2+x))^2 +
      if x≤d then (1+x-d)^2/2 else 1-(1+d-x)^2/2
    let r := fun d : ℝ => L d (1/8)-L d (d/3)
    max (r 0) (r (1/2)) < r (3*(1/8)/5) := by
  have h := folded_gap_threshold_regret.2.2.1 (1/8) (by constructor <;> norm_num)
  dsimp only at h ⊢
  rw [h.1,h.2]; norm_num
