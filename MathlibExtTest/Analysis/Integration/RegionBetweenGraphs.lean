/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.RegionBetweenGraphs

open Set MeasureTheory Bornology RegionBetween

-- At the pinched end of a triangular region, the vertical section of the closure is a singleton.
example {y : ℝ} (hy : (0, y) ∈ closure (regionBetween (fun _ => 0) id (Ioo (0 : ℝ) 1))) :
    y = 0 := by
  have H := closure_subset_closed_strip zero_le_one continuousOn_const continuousOn_id hy
  exact le_antisymm H.2.2 H.2.1

-- The graphs cross at zero: the region has no positive-x fibres but still has null boundary.
example : IsBounded (regionBetween id Neg.neg (Ioo (-1 : ℝ) 1)) ∧
    volume (frontier (regionBetween id Neg.neg (Ioo (-1 : ℝ) 1))) = 0 :=
  isBounded_and_null_frontier (by norm_num) continuousOn_id continuousOn_id.neg

-- On the open unit square, integrating the constant one recovers its area.
example : (∫ _z in regionBetween (fun _ : ℝ => 0) (fun _ => 1) (Ioo 0 1), (1 : ℝ)) = 1 := by
  have H : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) (Icc 0 1 ×ˢ Icc 0 1) :=
    continuousOn_const.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hint := H.mono_set (show regionBetween (fun _ : ℝ => 0) (fun _ => 1) (Ioo 0 1) ⊆ _ from
    fun _ hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩)
  rw [integral_eq_iterated zero_le_one continuousOn_const continuousOn_const
    (fun _ _ => zero_le_one) hint]
  simp
