/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FoldedProductThresholdRisk
import Mathlib.Tactic

open MeasureTheory InformationTheory

-- A half-unit misplacement leaves risk 5/384, strictly below discarding the bit.
example : let R := fun q : ℝ => ∫ a in (0:ℝ)..q,2*(1-a)*(a^2/4)
    R (1/2)=5/384 ∧ R (1/2)<R 1 := by
  intro R
  have h := folded_product_threshold_risk.2.2
  refine ⟨(h.1 (1/2)).trans (by norm_num),?_⟩
  exact h.2.2.2.1 (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num)
