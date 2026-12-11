/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.Analysis.PDE.LaplaceHarnack
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Liouville's theorem for nonnegative harmonic functions

Let $h\ge0$ be harmonic on $\mathbb R^n$ and $d=|x-y|$. The ball $B(x,R)$ lies in $B(y,R+d)$,
so the nested-ball comparison from the mean value property gives
$h(x)\,|B(x,R)|\le h(y)\,|B(y,R+d)|$. Hence $h(x)\le((R+d)/R)^nh(y)$ for every $R>0$, and
letting $R\to\infty$ gives $h(x)\le h(y)$.
-/

public section

open MeasureTheory Metric Set Filter Topology InnerProductSpace
open MathlibExt.Analysis.PDE.LaplaceMeanValueWanted

namespace NonnegHarmonicLiouville

/-- **Liouville's theorem for nonnegative harmonic functions.** If $h$ is harmonic and
nonnegative on $\mathbb R^n$, then $h$ is constant.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, Exercise 22.10, p. 336, https://bass.math.uconn.edu/. The proof is derived here. -/
theorem eq_of_harmonicOnNhd_univ_of_nonneg {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : HarmonicOnNhd h univ) (hpos : ∀ x, 0 ≤ h x) (x y : EuclideanSpace ℝ (Fin n)) :
    h x = h y := by
  -- one-sided comparison
  have key : ∀ a b : EuclideanSpace ℝ (Fin n), h a ≤ h b := by
    intro a b
    set d := dist a b
    set V := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    have hV : 0 < V := ENNReal.toReal_pos (measure_closedBall_pos volume 0 one_pos).ne'
      measure_closedBall_lt_top.ne
    have hbound : ∀ R : ℝ, 0 < R → h a ≤ ((R + d) / R) ^ n * h b := by
      intro R hR
      have hsub : closedBall a R ⊆ closedBall b (R + d) := closedBall_subset_closedBall' le_rfl
      have hle := harmonic_le_mul_of_closedBall_subset isOpen_univ hh (fun z _ ↦ hpos z)
        hR (show 0 < R + d by positivity) hsub (subset_univ _)
      rw [Measure.addHaar_real_closedBall' volume _ (by positivity : 0 ≤ R + d),
        Measure.addHaar_real_closedBall' volume _ hR.le, finrank_euclideanSpace,
        Fintype.card_fin] at hle
      change h a ≤ (R + d)^n * V / (R^n * V) * h b at hle
      simpa only [div_pow, mul_div_mul_right _ _ hV.ne'] using hle
    -- let `R → ∞`
    have hlim : Tendsto (fun R : ℝ ↦ ((R + d) / R) ^ n * h b) atTop (𝓝 (h b)) := by
      have h1 : Tendsto (fun R : ℝ ↦ (R + d) / R) atTop (𝓝 1) := by
        have : Tendsto (fun R : ℝ ↦ 1 + d * R⁻¹) atTop (𝓝 (1 + d * 0)) :=
          tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul d)
        rw [mul_zero, add_zero] at this
        refine this.congr' ((eventually_gt_atTop 0).mono fun R hR ↦ ?_)
        field_simp
      simpa using (h1.pow n).mul_const (h b)
    exact ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, fun R hR ↦ hbound R (by linarith)⟩)
  exact le_antisymm (key x y) (key y x)

end NonnegHarmonicLiouville
