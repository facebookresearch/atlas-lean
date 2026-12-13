/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CappedPanelMaximumRatios
import Mathlib.Tactic

-- Sample ordered panels with replacement from two explicit ticket lists.
-- The full single, pair-maximum and triple-maximum histogram denominators
-- differ; compare the independently normalized expectations at cap two.
example :
    let raw := fun (p : List ℕ) =>
      (p.sum,(p.flatMap fun a => p.map fun b => min 2 (max a b)).sum,
        (p.flatMap fun a => p.flatMap fun b => p.map fun c => min 2 (max a (max b c))).sum)
    raw [1,2]=(3,7,15) ∧ raw [1,1,2]=(4,14,46) ∧
      (7/4:ℚ)/(3/2)=(14/9:ℚ)/(4/3) ∧ (15/8:ℚ)/(3/2)≠(46/27:ℚ)/(4/3) := by
  refine ⟨by decide,by decide,by norm_num,by norm_num⟩
