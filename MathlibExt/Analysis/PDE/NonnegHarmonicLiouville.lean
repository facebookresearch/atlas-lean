/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.Analysis.PDE.LaplaceMeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Liouville's theorem for nonnegative harmonic functions

Let $h\ge0$ be harmonic on $\mathbb R^n$. By the mean value property,
$h(x)\,|B(x,R)|=\int_{B(x,R)}h\le\int_{B(y,R+d)}h=h(y)\,|B(y,R+d)|$ with $d=|x-y|$, since the
first ball lies in the second and $h\ge0$. Hence $h(x)\le((R+d)/R)^nh(y)$ for every $R>0$, and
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
  have hmv := (harmonicOnNhd_iff_forall_average_closedBall isOpen_univ hh.contDiffOn).mp hh
  have hcont : Continuous h := continuous_iff_continuousAt.mpr fun z ↦
    ((hh z (mem_univ z)).1.continuousAt)
  -- the integral over a ball is the centre value times the volume
  have hint : ∀ c : EuclideanSpace ℝ (Fin n), ∀ r : ℝ, 0 < r →
      ∫ z in closedBall c r, h z = volume.real (closedBall c r) * h c := fun c r hr ↦ by
    have := hmv c r hr (subset_univ _)
    rw [setAverage_eq, smul_eq_mul] at this
    have hv : volume.real (closedBall c r) ≠ 0 :=
      (ENNReal.toReal_pos (measure_closedBall_pos volume c hr).ne'
        measure_closedBall_lt_top.ne).ne'
    rw [← this, measureReal_def, ← mul_assoc, mul_inv_cancel₀ (by simpa [measureReal_def] using hv),
      one_mul]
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
      have hle : ∫ z in closedBall a R, h z ≤ ∫ z in closedBall b (R + d), h z :=
        setIntegral_mono_set (hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
          (ae_of_all _ fun z ↦ hpos z) (Eventually.of_forall hsub)
      rw [hint a R hR, hint b (R + d) (by positivity),
        Measure.addHaar_real_closedBall' volume a hR.le,
        Measure.addHaar_real_closedBall' volume b (by positivity), finrank_euclideanSpace,
        Fintype.card_fin] at hle
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [hle]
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
