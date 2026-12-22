/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SoftOrderRepairRiskBoundary
import Mathlib.Tactic

open MeasureTheory InformationTheory

-- With a possible reversal of 3/4, shrinking violations by 5/7 is safe; any larger
-- fraction fails at some admissible true gap.
example (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    let Q := fun d t : ℝ => (∫ z in (-1:ℝ)..1,(z-t*min (d+z) 0)^2)/2
    (∀ d≥-(3/4:ℝ),Q d t≤Q d 0) ↔ t≤5/7 := by
  intro Q
  have h := (soft_order_repair_risk_boundary (3/4) (by constructor <;> norm_num)).2.1 t ht
  refine h.trans ?_; constructor <;> intro z <;> linarith only [z]
