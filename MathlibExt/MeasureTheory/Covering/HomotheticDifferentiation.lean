/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Action

/-!
# Lebesgue differentiation along homothetic copies of a bounded open set

Let $A$ be a bounded open set, contained in the closed ball of radius $R$ about $0$. The set
$x+rA$ lies in the closed ball of radius $rR$ about $x$, and its measure is $r^n|A|$, a fixed
fraction of the measure of that ball. So the average of $|f-f(x)|$ over $x+rA$ is at most a
constant times its average over the ball, which tends to $0$ at almost every $x$ by the Lebesgue
differentiation theorem for balls.
-/

public section

open MeasureTheory Filter Topology Metric Set
open scoped Pointwise

namespace HomotheticDifferentiation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Averages over shrinking homothetic copies of a bounded open set converge a.e.** Let $\mu$ be
an additive Haar measure on a finite-dimensional real normed space, let $A$ be a nonempty bounded
open set and let $f$ be locally integrable. For $\mu$-almost every $x$, the average of $f$ over
$x+rA=\{x+ra: a\in A\}$ tends to $f(x)$ as $r\to0^+$.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, Exercise 24.2, p. 366, for an integrable function and Lebesgue measure on $\mathbb R^n$,
https://bass.math.uconn.edu/. The statement for locally integrable functions and Haar measures
and the proof are derived here. -/
theorem ae_tendsto_setAverage_vadd_smul {A : Set E} (hA : IsOpen A)
    (hAb : Bornology.IsBounded A) (hAne : A.Nonempty) {f : E → ℝ}
    (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r : ℝ ↦ ⨍ y in x +ᵥ r • A, f y ∂μ) (𝓝[>] 0) (𝓝 (f x)) := by
  obtain ⟨R₀, hR₀⟩ := hAb.subset_closedBall 0
  set R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hAR : A ⊆ closedBall 0 R := hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  set n := Module.finrank ℝ E
  have hA0 : 0 < μ A := hA.measure_pos μ hAne
  have hAfin : μ A < ⊤ := (measure_mono hAR).trans_lt measure_closedBall_lt_top
  have hAr : 0 < μ.real A := ENNReal.toReal_pos hA0.ne' hAfin.ne
  set V := μ.real (closedBall (0 : E) 1)
  have hV : 0 < V := ENNReal.toReal_pos (measure_closedBall_pos μ 0 one_pos).ne'
    measure_closedBall_lt_top.ne
  set C := R ^ n * V / μ.real A
  have hC : 0 ≤ C := by positivity
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub μ hf 1] with x hx
  have hball := hx (l := 𝓝[>] (0 : ℝ)) (fun _ ↦ x) (fun r ↦ R * r)
    (by
      have h1 : Tendsto (fun r : ℝ ↦ R * r) (𝓝[>] 0) (𝓝 (R * 0)) :=
        (tendsto_nhdsWithin_of_tendsto_nhds (continuous_const_mul R).continuousAt.tendsto)
      rw [mul_zero] at h1
      refine tendsto_nhdsWithin_iff.mpr ⟨h1, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hR hr)
    (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact mem_closedBall_self (by have : (0 : ℝ) < r := hr; positivity))
  -- the comparison with balls
  have hbound : ∀ᶠ r in 𝓝[>] (0 : ℝ), |⨍ y in x +ᵥ r • A, f y ∂μ - f x| ≤
      C * ⨍ y in closedBall x (R * r), ‖f y - f x‖ ∂μ := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : (0 : ℝ) < r := hr
    set S := x +ᵥ r • A
    set B := closedBall x (R * r)
    have hSB : S ⊆ B := by
      rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      rw [mem_closedBall, dist_eq_norm]
      simp only [vadd_eq_add, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr0.le]
      rw [mul_comm R]
      gcongr
      simpa using hAR ha
    have hSmeas : μ S = ENNReal.ofReal (r ^ n) * μ A := by
      rw [measure_vadd, Measure.addHaar_smul, abs_of_nonneg (pow_nonneg hr0.le _)]
    have hSr : μ.real S = r ^ n * μ.real A := by
      rw [measureReal_def, hSmeas, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      rfl
    have hSpos : 0 < μ.real S := by rw [hSr]; positivity
    have hBr : μ.real B = (R * r) ^ n * V := Measure.addHaar_real_closedBall' μ x (by positivity)
    have hBpos : 0 < μ.real B := by rw [hBr]; positivity
    have hBfin : μ B ≠ ⊤ := measure_closedBall_lt_top.ne
    have hSfin : μ S ≠ ⊤ := ((measure_mono hSB).trans_lt measure_closedBall_lt_top).ne
    have hiB : IntegrableOn f B μ := hf.integrableOn_isCompact (isCompact_closedBall _ _)
    have hiS : IntegrableOn f S μ := hiB.mono_set hSB
    have hgB : IntegrableOn (fun y ↦ |f y - f x|) B μ :=
      (hiB.sub (integrableOn_const hBfin)).abs
    calc |⨍ y in S, f y ∂μ - f x|
        = |(μ.real S)⁻¹ * ∫ y in S, (f y - f x) ∂μ| := by
          rw [setAverage_eq, smul_eq_mul, integral_sub hiS (integrableOn_const hSfin),
            setIntegral_const, smul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hSpos.ne',
            one_mul]
      _ ≤ (μ.real S)⁻¹ * ∫ y in S, |f y - f x| ∂μ := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hSpos)]
          gcongr
          exact abs_integral_le_integral_abs
      _ ≤ (μ.real S)⁻¹ * ∫ y in B, |f y - f x| ∂μ :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hgB
            (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall hSB))
            (inv_nonneg.mpr hSpos.le)
      _ = C * ⨍ y in B, ‖f y - f x‖ ∂μ := by
          rw [setAverage_eq, smul_eq_mul]
          simp_rw [Real.norm_eq_abs]
          generalize ∫ y in B, |f y - f x| ∂μ = I
          rw [hSr, hBr, mul_pow]
          simp only [C]
          field_simp
  -- squeeze
  have hlim : Tendsto (fun r : ℝ ↦ C * ⨍ y in closedBall x (R * r), ‖f y - f x‖ ∂μ) (𝓝[>] 0)
      (𝓝 0) := by
    simpa using hball.const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hbound.mono fun r hr ↦ by rw [Real.norm_eq_abs]; exact hr) hlim

end HomotheticDifferentiation
