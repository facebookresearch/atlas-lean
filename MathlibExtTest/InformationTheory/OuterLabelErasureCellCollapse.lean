/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.OuterLabelErasureCellCollapse
import Mathlib.Tactic

open InformationTheory

-- At four labels retained out of five, keeping two nonempty outer cells is strictly suboptimal.
example {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : a + b ≤ 1) (y : ℝ) :
    1/4 < a^3+(1-a-b)^3+b^3+12*(1-(4/5:ℝ))*(a*(a/2-y)^2+b*(1-b/2-y)^2) := by
  have h := outer_label_erasure_cell_collapse ha.le hb.le hs
    (show (0:ℝ)<4/5 by norm_num) (by norm_num) y
  norm_num at h ⊢
  exact lt_of_le_of_ne h.1 (fun e => by
    rcases (h.2.mp e.symm).2.1 with h | h <;> linarith)
