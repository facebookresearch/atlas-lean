/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.LipschitzChordDeficit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Set AffineMap
open scoped NNReal

-- Lebl's exercise: a bound on the entire derivative range supplies a Lipschitz constant.
example {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hb : Bornology.IsBounded (range (deriv f))) :
    ∃ K : ℝ≥0, LipschitzWith K f := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hb
  refine ⟨r.toNNReal, lipschitzWith_of_nnNorm_deriv_le hf fun x => ?_⟩
  have h := hr (mem_range_self x)
  change ‖deriv f x‖ ≤ (r.toNNReal : ℝ)
  exact (show ‖deriv f x‖ ≤ r by simpa using h).trans (Real.le_coe_toNNReal r)

-- If the endpoints already use the whole distance allowance, every intermediate value is forced.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {K : ℝ≥0} {f : ℝ → H}
    (hf : LipschitzWith K f) (hsat : dist (f 0) (f 1) = K) {s : ℝ} (hs : s ∈ Icc 0 1) :
    f s = lineMap (f 0) (f 1) s := by
  have he := LipschitzOnWith.dist_sq_chord_le (a := 0) (b := 1) zero_le_one hf.lipschitzOnWith hs
  simp [hsat] at he
  exact he

-- A point satisfying only the first endpoint constraint need not be attainable.
example : ¬ ∃ f : ℝ → ℝ, LipschitzWith 1 f ∧ f 0 = 0 ∧ f 1 = -1 ∧ f 2 = 2 := by
  intro h
  have he := (LipschitzWith.exists_curve_three_values_iff (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 2) 1 (0 : ℝ) (-1) 2).mp h
  norm_num [Real.dist_eq] at he

-- The factor 1/4 at the midpoint is attained with distinct endpoints, not just a constant path.
-- The two legs of this triangle have length 5; the chord has length 6 and the height is 4.
example : ∃ f : ℝ → ℂ, LipschitzWith 1 f ∧ f (-5) = -3 ∧ f 5 = 3 ∧
    dist (f 0) (lineMap (f (-5)) (f 5) (1 / 2 : ℝ)) ^ 2 =
      (1 / 4 : ℝ) * (10 ^ 2 - dist (f (-5)) (f 5) ^ 2) ∧
    dist (f 0) (lineMap (f (-5)) (f 5) (1 / 2 : ℝ)) ^ 2 = 16 := by
  let w : ℂ := ⟨0, 4⟩
  have h₁ : dist (-3 : ℂ) w ^ 2 = 25 := by
    rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]; norm_num [w, Complex.sub_re,
      Complex.sub_im]
  have h₂ : dist w (3 : ℂ) ^ 2 = 25 := by
    rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]; norm_num [w, Complex.sub_re,
      Complex.sub_im]
  obtain ⟨f, hf, ha, ht, hb⟩ := (LipschitzWith.exists_curve_three_values_iff
    (by norm_num : (-5 : ℝ) < 0) (by norm_num : (0 : ℝ) < 5) 1 (-3 : ℂ) w 3).mpr
    ⟨by norm_num; nlinarith [show 0 ≤ dist (-3 : ℂ) w from dist_nonneg],
      by norm_num; nlinarith [show 0 ≤ dist w (3 : ℂ) from dist_nonneg]⟩
  refine ⟨f, hf, ha, hb, ?_⟩
  have hmid : lineMap (-3 : ℂ) 3 (1 / 2 : ℝ) = 0 := by
    rw [lineMap_apply_module, Complex.real_smul, Complex.real_smul]; push_cast; ring
  rw [ha, hb, ht, hmid]
  norm_num [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, w]
