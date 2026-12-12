/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.GrowthFragmentation.MomentBalance
import Mathlib.Tactic.NormNum

/-! # A nonzero boundary contribution with no births or deaths -/

open Set Filter MeasureTheory GrowthFragmentation
open scoped Topology Interval

-- On [0,1], W(t,x) = t and F(x) = -x. All increase in cell number comes from the boundary.
example (t : ℝ) : HasDerivAt (fun s : ℝ ↦ ∫ _x in (0 : ℝ)..1, s) 1 t := by
  let F := fun x : ℝ ↦ -x
  have hF (x : ℝ) : HasDerivAt F (-1) x := (hasDerivAt_id x).neg
  have hr : MomentRegularAt 0 1 t (fun _ ↦ 1) F (fun _ ↦ 0)
      (fun _ _ ↦ 0) (fun s _ ↦ s) := by
    constructor
    · exact continuous_neg.continuousOn
    · simpa only [funext (fun x ↦ (hF x).deriv)] using
        (intervalIntegrable_const (μ := volume) (a := 0) (b := 1) (c := (-1 : ℝ)))
    · exact intervalIntegrable_const
    · exact intervalIntegrable_const
    · simp
    · exact .of_forall fun _ ↦ aestronglyMeasurable_const
    · refine ⟨univ, univ_mem, fun _ ↦ 1, intervalIntegrable_const, ?_⟩
      filter_upwards with x _
      simpa [id_def] using (LipschitzWith.id.lipschitzOnWith (s := (univ : Set ℝ)))
  have h := hasDerivAt_moment (d := 0) (w' := fun _ ↦ 0) zero_le_one hr
    (fun x _ ↦ (hF x).differentiableAt) continuousOn_const
    (fun x _ ↦ hasDerivAt_const x 1) intervalIntegrable_const (fun x _ ↦ by
      simpa [balanceRate, (hF x).deriv] using hasDerivAt_id' t)
  simpa [F] using h
