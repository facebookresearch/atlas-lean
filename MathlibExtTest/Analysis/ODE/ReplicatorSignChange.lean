/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.Linarith
import MathlibExt.Analysis.ODE.ReplicatorSignChange

open Set MathlibExt.Analysis.ODE MathlibExt.Dynamics.EquilibriumStability

-- A clipped linear `G` that changes sign at `1/2`.
private noncomputable def clippedG (y : ℝ) : ℝ := max (-1) (min 1 (1 / 2 - y))

-- The frequency `1/2` is globally stable on `(0, 1)` for `x' = x (1 - x) G(x)`.
example : IsGloballyStable
    (fun x => IsIntegralCurveOn x (fun _ y => y * (1 - y) * clippedG y) (Ici 0)) (1 / 2)
    (Ioo 0 1) := by
  refine isGloballyStable_of_replicator (fun y => ?_) ?_ ⟨by norm_num, by norm_num⟩
    (fun y _ hy => ?_) (fun y _ hy => ?_)
  · rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · exact (continuous_const.max (continuous_const.min
      (continuous_const.sub continuous_id))).continuousOn
  · exact lt_max_of_lt_right (lt_min one_pos (by linarith))
  · exact max_lt (by norm_num) ((min_le_right _ _).trans_lt (by linarith))

-- With `G = 1`, a solution starting at `1/4` stays in `(0, 1)`.
example {x : ℝ → ℝ} (hx : IsIntegralCurveOn x (fun _ y => y * (1 - y) * 1) (Ici 0))
    (hx0 : x 0 = 1 / 4) {t : ℝ} (ht : 0 ≤ t) : x t ∈ Ioo (0 : ℝ) 1 :=
  mem_Ioo_of_replicator (G := fun _ => 1) (fun _ => by simp) hx
    (by rw [hx0]; constructor <;> norm_num) ht
