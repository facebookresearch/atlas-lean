/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SamplingSpeed

open Set Filter MeasureTheory ProbabilityTheory MathlibExt.SamplingSpeed
open scoped Topology NNReal ENNReal

namespace SamplingSpeedTest

private noncomputable abbrev U := (volume : Measure ℝ).restrict (Icc 0 1)
private noncomputable abbrev shift (a : ℝ) := U.map (fun t ↦ a + t)
private instance instIsProbabilityMeasureU : IsProbabilityMeasure U :=
  ⟨by simp [U, Real.volume_Icc]⟩
private instance instIsProbabilityMeasureShift (a : ℝ) : IsProbabilityMeasure (shift a) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_const_add a).aemeasurable).mpr inferInstance

private lemma cdf_shift (a x : ℝ) : cdf (shift a) x = max (min (x-a) 1) 0 := by
  rw [cdf_eq_real, measureReal_def, Measure.map_apply (measurable_const_add a) measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage (measurable_const_add a))]
  have eq : (fun t : ℝ ↦ a + t) ⁻¹' Iic x ∩ Icc 0 1 = Icc 0 (min (x-a) 1) := by
    ext t; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc, le_min_iff]; grind
  rw [eq, ← measureReal_def, Real.volume_real_Icc, sub_zero]

private lemma quantile_shift (a : ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    cdfQuantile (shift a) u = a + u := by
  apply le_antisymm
  · apply (cdfQuantile_le_iff _ hu).mpr; simp [cdf_shift, min_eq_left hu.2.le, max_eq_left hu.1.le]
  · have h := cdfQuantile_mem (shift a) hu; rw [cdf_shift, le_max_iff] at h
    rcases h with h | h
    · linarith [(le_min_iff.mp h).1]
    · linarith [hu.1]

-- The uniform law on any interval of length one needs speed at least one.
private lemma shift_speed (a : ℝ) (K : ℝ≥0) :
    (∃ f : ℝ → ℝ, LipschitzWith K f ∧ U.map f = shift a) ↔ 1 ≤ K := by
  rw [(sampler_iff (shift a) K).2]; constructor
  · intro h
    have H := h.dist_le_mul (1/4) (by constructor <;> norm_num) (3/4) (by constructor <;> norm_num)
    rw [quantile_shift _ (by constructor <;> norm_num),
      quantile_shift _ (by constructor <;> norm_num), Real.dist_eq, Real.dist_eq] at H
    have eq : a + 1/4 - (a + 3/4) = -(1/2 : ℝ) := by ring
    rw [eq] at H; norm_num at H; exact H
  · intro h; apply LipschitzOnWith.of_dist_le_mul; intro u hu v hv
    rw [quantile_shift _ hu, quantile_shift _ hv, dist_add_left]; exact le_mul_of_one_le_left
      dist_nonneg (show (1 : ℝ) ≤ K from h)

-- For a translated unit interval the open-interval mass test is itself sharp at speed one.
example (a : ℝ) (K : ℝ≥0) : (∀ l r : ℝ, l < r → 0 < shift a (Iic l) → 0 < shift a (Ici r) →
    r-l ≤ K * (shift a).real (Ioo l r)) ↔ 1 ≤ K :=
  ((sampler_iff (shift a) K).1.symm).trans (shift_speed a K)

-- The unit coefficient of the cdf error cannot be decreased: two translates of the
-- uniform law have both cdf gap and quantile gap exactly h, for each 0 < h < 1.
example {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    (∀ x, |cdf (shift 0) x - cdf (shift h) x| ≤ h) ∧
    |cdf (shift 0) h - cdf (shift h) h| = h ∧
    ∀ u ∈ Ioo (0 : ℝ) 1, |cdfQuantile (shift 0) u - cdfQuantile (shift h) u| = h := by
  have lip : LipschitzWith 1 (fun x : ℝ ↦ max (min x 1) 0) :=
    (LipschitzWith.id.min_const 1).max_const 0
  refine ⟨fun x ↦ ?_, ?_, fun u hu ↦ ?_⟩
  · simpa [cdf_shift, Real.dist_eq, abs_of_nonneg hh.1.le] using lip.dist_le_mul x (x-h)
  · simp [cdf_shift, min_eq_left hh.2.le, max_eq_left hh.1.le, abs_of_nonneg hh.1.le]
  · simp [quantile_shift _ hu, abs_of_nonneg hh.1.le]

-- Conversely, translating a unit interval by h costs at least h in cdf error:
-- use the cdf-to-quantile theorem at the midpoint for any proposed tolerance below one.
example {h d : ℝ} (hh : 0 ≤ h) (hd : 0 ≤ d) (hd' : d < 1)
    (gap : ∀ x, |cdf (shift 0) x - cdf (shift h) x| ≤ d) : h ≤ d := by
  have lip (a : ℝ) := (sampler_iff (shift a) 1).2.mp ((shift_speed a 1).mpr le_rfl)
  have mid : (1/2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  have q := quantile_gap_le (shift 0) (shift h) hd hd' (lip 0) (lip h) gap mid
  rw [quantile_shift _ mid, quantile_shift _ mid] at q
  simpa [show 0 + 1/2 - (h+1/2) = -h by ring, abs_of_nonneg hh] using q

-- At cdf error one, two separated uniform laws can have quantile gaps larger than one,
-- even with unit speed. Thus the strict restriction on the cdf error cannot be dropped.
example : (∀ x, |cdf (shift 0) x - cdf (shift 5) x| ≤ 1) ∧
    (∀ a : ℝ, LipschitzOnWith 1 (cdfQuantile (shift a)) (Ioo 0 1)) ∧
    |cdfQuantile (shift 0) (1/2) - cdfQuantile (shift 5) (1/2)| = 5 := by
  refine ⟨fun x ↦ abs_le.mpr ⟨?_, ?_⟩, fun a ↦ ?_, ?_⟩
  · linarith [cdf_nonneg (shift 0) x, cdf_le_one (shift 5) x]
  · linarith [cdf_nonneg (shift 5) x, cdf_le_one (shift 0) x]
  · apply LipschitzOnWith.of_dist_le_mul; intro u hu v hv
    simp [quantile_shift _ hu, quantile_shift _ hv]
  · rw [quantile_shift _ (by constructor <;> norm_num),
      quantile_shift _ (by constructor <;> norm_num)]
    norm_num

private abbrev Fits (p d : ℝ) (K : ℝ≥0) := ∃ f : ℝ → ℝ, LipschitzWith K f ∧ ∀ x : ℝ,
  |cdf (U.map f) x - (if x < 0 then 0 else if x < 2 then p else 1)| ≤ d

-- At speed four, equal masses separated by two have best cdf error 1/4, attained.
example {d : ℝ} (hd : 0 ≤ d) : Fits (1/2) d 4 ↔ 1/4 ≤ d := by
  rw [Fits, two_point_threshold (by norm_num) (by constructor <;> norm_num) hd]
  norm_num; constructor <;> grind

-- Dropping a rare atom is better than spending time crossing: zero speed suffices.
example {d : ℝ} (hd : 0 ≤ d) : Fits (1/7) d 0 ↔ 1/7 ≤ d := by
  rw [Fits, two_point_threshold (by norm_num) (by constructor <;> norm_num) hd]
  norm_num; intro h; linarith

-- No finite speed realizes the nondegenerate two-point cdf without error.
example {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (K : ℝ≥0) : ¬ Fits p 0 K := by
  rw [Fits, two_point_threshold (by norm_num) (Ioo_subset_Icc_self hp) le_rfl]
  simp; grind [hp.1, hp.2]

-- Lebl, Basic Analysis I, v6.3, §6.2, Exercise 6.2.18(b), p. 245: a single Lipschitz
-- bound passes through pointwise limits. Applying this on the open interval of quantile
-- levels produces an actual sampler of the limiting law with that very same bound.
example (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (K : ℝ≥0)
    (sam : ∀ n, ∃ f : ℝ → ℝ, LipschitzWith K f ∧ U.map f = μ n)
    (lim : ∀ u ∈ Ioo (0 : ℝ) 1, Tendsto (fun n ↦ cdfQuantile (μ n) u) atTop (𝓝 (cdfQuantile ν u))) :
    ∃ g : ℝ → ℝ, LipschitzWith K g ∧ U.map g = ν := by
  apply (sampler_iff ν K).2.mpr; apply LipschitzOnWith.of_dist_le_mul; intro u hu v hv
  exact le_of_tendsto' ((lim u hu).dist (lim v hv)) fun n ↦
    ((sampler_iff (μ n) K).2.mp (sam n)).dist_le_mul u hu v hv

end SamplingSpeedTest
