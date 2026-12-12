/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SchauderCompactImage
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Tests for Schauder's fixed-point theorem with relatively compact image

The affine map `x ↦ x / 2 + 1 / 4` on `[0, 1]` has the fixed point `1 / 2`; the map
`x ↦ 1 / (1 + x)` on the unbounded ray `[0, ∞)` has a fixed point although the domain
is neither compact nor bounded; the squaring map on the complex unit disc has a fixed
point. Each case applies `exists_fixedPoint` and checks the conclusion.
-/

namespace MathlibExtTest.Analysis.SchauderCompactImage

example : ∃ x ∈ Set.Icc (0 : ℝ) 1, x / 2 + 1 / 4 = x ∧ x = 1 / 2 := by
  have hcont : ContinuousOn (fun x : ℝ => x / 2 + 1 / 4) (Set.Icc 0 1) :=
    ((continuous_id.div_const 2).add continuous_const).continuousOn
  obtain ⟨x, hx, hfix⟩ := MathlibExt.Analysis.SchauderCompactImage.exists_fixedPoint
    (𝕜 := ℝ) (E := ℝ) (C := Set.Icc (0 : ℝ) 1) (f := fun x : ℝ => x / 2 + 1 / 4)
    (Set.nonempty_Icc.mpr (by norm_num)) isClosed_Icc (convex_Icc 0 1)
    (fun x hx => Set.mem_Icc.mpr ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩)
    hcont (isCompact_Icc.image_of_continuousOn hcont).closure
  exact ⟨x, hx, hfix, by linarith⟩

example : ∃ x ∈ Set.Ici (0 : ℝ), 1 / (1 + x) = x := by
  have hcont : ContinuousOn (fun x : ℝ => 1 / (1 + x)) (Set.Ici 0) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id) (fun x hx => by
      have hx0 : (0 : ℝ) ≤ x := hx
      exact ne_of_gt (by linarith))
  have him : (fun x : ℝ => 1 / (1 + x)) '' Set.Ici 0 ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro y ⟨x, hx, rfl⟩
    have hx0 : (0 : ℝ) ≤ x := hx
    refine Set.mem_Icc.mpr ⟨one_div_nonneg.mpr (by linarith), ?_⟩
    exact (div_le_one (by linarith : (0 : ℝ) < 1 + x)).mpr (by linarith)
  have hcompact : IsCompact (closure ((fun x : ℝ => 1 / (1 + x)) '' Set.Ici 0)) :=
    IsCompact.of_isClosed_subset isCompact_Icc isClosed_closure
      (closure_minimal him isClosed_Icc)
  obtain ⟨x, hx, hfix⟩ := MathlibExt.Analysis.SchauderCompactImage.exists_fixedPoint
    (𝕜 := ℝ) (E := ℝ) (C := Set.Ici (0 : ℝ)) (f := fun x : ℝ => 1 / (1 + x))
    Set.nonempty_Ici isClosed_Ici (convex_Ici 0)
    (fun x hx => by
      have hx0 : (0 : ℝ) ≤ x := hx
      exact Set.mem_Ici.mpr (one_div_nonneg.mpr (by linarith)))
    hcont hcompact
  exact ⟨x, hx, hfix⟩

example : ∃ z ∈ Metric.closedBall (0 : ℂ) 1, z * z = z := by
  have him : (fun z : ℂ => z * z) '' Metric.closedBall (0 : ℂ) 1 ⊆
      Metric.closedBall (0 : ℂ) 1 := by
    rintro w ⟨z, hz, rfl⟩
    have hz0 : ‖z‖ ≤ 1 := by
      simpa [dist_zero_right] using Metric.mem_closedBall.mp hz
    have h1 : ‖z * z‖ ≤ 1 := by
      rw [norm_mul]
      nlinarith [hz0, norm_nonneg z]
    exact Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using h1)
  have hmaps : Set.MapsTo (fun z : ℂ => z * z) (Metric.closedBall (0 : ℂ) 1)
      (Metric.closedBall (0 : ℂ) 1) :=
    fun z hz => him ⟨z, hz, rfl⟩
  have hcont : ContinuousOn (fun z : ℂ => z * z) (Metric.closedBall (0 : ℂ) 1) :=
    (continuous_id.mul continuous_id).continuousOn
  have hcompact : IsCompact (closure ((fun z : ℂ => z * z) '' Metric.closedBall (0 : ℂ) 1)) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) isClosed_closure
      (closure_minimal him Metric.isClosed_closedBall)
  obtain ⟨z, hz, hfix⟩ := MathlibExt.Analysis.SchauderCompactImage.exists_fixedPoint
    (𝕜 := ℂ) (E := ℂ) (C := Metric.closedBall (0 : ℂ) 1) (f := fun z : ℂ => z * z)
    (Metric.nonempty_closedBall.mpr (by norm_num)) Metric.isClosed_closedBall
    (convex_closedBall 0 1) hmaps hcont hcompact
  exact ⟨z, hz, hfix⟩

end MathlibExtTest.Analysis.SchauderCompactImage
