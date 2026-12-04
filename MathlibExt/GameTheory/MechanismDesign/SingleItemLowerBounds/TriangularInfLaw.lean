/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.ThresholdChordPricing
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-! # The limit triangular law `TRI(∞)`

`TRI(∞)` is the limit, as `N → ∞`, of the triangular laws `TRI(N, 1 / N)`: its CDF is
`p / (p + 1)` on `[0, ∞)`, so every price `p ≥ 0` sells with probability `1 / (p + 1)` and earns
`p / (p + 1) < 1`, with supremum `1` not attained. It has no top atom and is not a `triLaw`;
it is built here as the image of the uniform law on `[0, 1)` under its quantile function
`u ↦ u / (1 - u)` (`triangularInfLaw`). Triangular laws with a finite top value are
`triLaw` (`TriangularValueLaw`); the degenerate case `q = 1` is a point mass.

* `triangularInfLaw_real_Iic`, `triangularInfLaw_real_Iio`, `triangularInfLaw_real_Ici`: its
  CDF, strict CDF and sale probability.
* `isRegular_triangularInfLaw`: regularity in the sense of `IsRegular`; its revenue curve is
  `1 - s` on `(0, 1]` (`concaveOn_revenueCurve_triangularInfLaw`, concave on `[0, 1]` too).

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, “Tight revenue gaps among simple mechanisms”,
SIAM J. Comput. (2020), §2.1 (the law `TRI(∞)`).
-/

open Set MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing


/-! ## The uniform base law -/

/-- The uniform probability law on `[0, 1)`. -/
noncomputable def unitUniform : Measure ℝ := volume.restrict (Ico 0 1)

instance : IsProbabilityMeasure unitUniform := ⟨by simp [unitUniform]⟩

theorem unitUniform_real_of_inter_eq_Icc {S : Set ℝ} {c : ℝ} (hc0 : 0 ≤ c)
    (h : S ∩ Ico 0 1 = Icc 0 c) (hS : MeasurableSet S) : unitUniform.real S = c := by
  rw [unitUniform, measureReal_def, Measure.restrict_apply hS, h, Real.volume_Icc]
  simp [hc0]

theorem unitUniform_real_of_inter_eq_Ico {S : Set ℝ} {c : ℝ} (hc0 : 0 ≤ c)
    (h : S ∩ Ico 0 1 = Ico 0 c) (hS : MeasurableSet S) : unitUniform.real S = c := by
  rw [unitUniform, measureReal_def, Measure.restrict_apply hS, h, Real.volume_Ico]
  simp [hc0]

theorem unitUniform_real_of_inter_eq_self {S : Set ℝ} (h : Ico 0 1 ⊆ S)
    (hS : MeasurableSet S) : unitUniform.real S = 1 := by
  rw [unitUniform, measureReal_def, Measure.restrict_apply hS, inter_eq_right.mpr h,
    Real.volume_Ico]
  simp

theorem unitUniform_real_of_inter_eq_empty {S : Set ℝ} (h : S ∩ Ico 0 1 = ∅)
    (hS : MeasurableSet S) : unitUniform.real S = 0 := by
  rw [unitUniform, measureReal_def, Measure.restrict_apply hS, h]
  simp

/-! ## Value laws as images of the uniform law -/

theorem map_unitUniform_real {g : ℝ → ℝ} (hg : Measurable g) {S : Set ℝ} (hS : MeasurableSet S) :
    (unitUniform.map g).real S = unitUniform.real (g ⁻¹' S) := by
  simp [measureReal_def, Measure.map_apply hg hS]

theorem isProbabilityMeasure_map_unitUniform {g : ℝ → ℝ} (hg : Measurable g) :
    IsProbabilityMeasure (unitUniform.map g) :=
  (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance


/-! ## `TRI(∞)` -/

/-- Quantile function of `TRI(∞)`. -/
noncomputable def triInfValue (u : ℝ) : ℝ := u / (1 - u)

theorem measurable_triInfValue : Measurable triInfValue := by
  unfold triInfValue; fun_prop

/-- The limit triangular law `TRI(∞)`, with CDF `p / (p + 1)` on `[0, ∞)`. -/
noncomputable def triangularInfLaw : Measure ℝ := unitUniform.map triInfValue

instance : IsProbabilityMeasure triangularInfLaw :=
  isProbabilityMeasure_map_unitUniform measurable_triInfValue

section TriInf

theorem triInfValue_le_iff {t u : ℝ} (ht : 0 ≤ t) (hu : u ∈ Ico (0 : ℝ) 1) :
    triInfValue u ≤ t ↔ u ≤ t / (t + 1) := by
  unfold triInfValue
  have h1 : 0 < 1 - u := by linarith [hu.2]
  rw [div_le_iff₀ h1, le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

theorem triInfValue_lt_iff {t u : ℝ} (ht : 0 ≤ t) (hu : u ∈ Ico (0 : ℝ) 1) :
    triInfValue u < t ↔ u < t / (t + 1) := by
  unfold triInfValue
  have h1 : 0 < 1 - u := by linarith [hu.2]
  rw [div_lt_iff₀ h1, lt_div_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

theorem triInfValue_nonneg {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) : 0 ≤ triInfValue u := by
  unfold triInfValue
  have h1 : 0 < 1 - u := by linarith [hu.2]
  exact div_nonneg hu.1 h1.le

theorem triInf_frac_lt_one {t : ℝ} (ht : 0 ≤ t) : t / (t + 1) < 1 := by
  rw [div_lt_one (by linarith)]; linarith

/-- `P(X ≤ t) = t / (t + 1)` for `X ~ TRI(∞)` and `t ≥ 0`. -/
theorem triangularInfLaw_real_Iic {t : ℝ} (ht : 0 ≤ t) :
    triangularInfLaw.real (Iic t) = t / (t + 1) := by
  rw [triangularInfLaw, map_unitUniform_real measurable_triInfValue measurableSet_Iic]
  refine unitUniform_real_of_inter_eq_Icc (by positivity) ?_
    (measurable_triInfValue measurableSet_Iic)
  ext u
  simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc]
  constructor
  · rintro ⟨h, hu⟩; exact ⟨hu.1, (triInfValue_le_iff ht hu).mp h⟩
  · rintro ⟨h0, h⟩
    have hu : u ∈ Ico (0 : ℝ) 1 := ⟨h0, lt_of_le_of_lt h (triInf_frac_lt_one ht)⟩
    exact ⟨(triInfValue_le_iff ht hu).mpr h, hu⟩

/-- `P(X < t) = t / (t + 1)` for `X ~ TRI(∞)` and `t ≥ 0`. -/
theorem triangularInfLaw_real_Iio {t : ℝ} (ht : 0 ≤ t) :
    triangularInfLaw.real (Iio t) = t / (t + 1) := by
  rw [triangularInfLaw, map_unitUniform_real measurable_triInfValue measurableSet_Iio]
  refine unitUniform_real_of_inter_eq_Ico (by positivity) ?_
    (measurable_triInfValue measurableSet_Iio)
  ext u
  simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_Ico]
  constructor
  · rintro ⟨h, hu⟩; exact ⟨hu.1, (triInfValue_lt_iff ht hu).mp h⟩
  · rintro ⟨h0, h⟩
    have hu : u ∈ Ico (0 : ℝ) 1 := ⟨h0, lt_trans h (triInf_frac_lt_one ht)⟩
    exact ⟨(triInfValue_lt_iff ht hu).mpr h, hu⟩

theorem triangularInfLaw_real_Iio_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    triangularInfLaw.real (Iio t) = 0 := by
  rw [triangularInfLaw, map_unitUniform_real measurable_triInfValue measurableSet_Iio]
  refine unitUniform_real_of_inter_eq_empty ?_ (measurable_triInfValue measurableSet_Iio)
  ext u
  simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_and]
  intro h hu
  linarith [triInfValue_nonneg hu]

theorem triangularInfLaw_real_Iic_of_neg {t : ℝ} (ht : t < 0) :
    triangularInfLaw.real (Iic t) = 0 := by
  rw [triangularInfLaw, map_unitUniform_real measurable_triInfValue measurableSet_Iic]
  refine unitUniform_real_of_inter_eq_empty ?_ (measurable_triInfValue measurableSet_Iic)
  ext u
  simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_and]
  intro h hu
  linarith [triInfValue_nonneg hu]

theorem ae_triangularInfLaw_nonneg : ∀ᵐ x ∂triangularInfLaw, 0 ≤ x := by
  rw [triangularInfLaw]
  refine (ae_map_iff measurable_triInfValue.aemeasurable measurableSet_Ici).mpr ?_
  rw [unitUniform, ae_restrict_iff' measurableSet_Ico]
  exact Filter.Eventually.of_forall fun u hu => triInfValue_nonneg hu

/-- Every price `p ≥ 0` sells to a `TRI(∞)` bidder with probability `1 / (p + 1)`. -/
theorem triangularInfLaw_real_Ici {p : ℝ} (hp : 0 ≤ p) :
    triangularInfLaw.real (Ici p) = 1 / (p + 1) := by
  rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ,
    triangularInfLaw_real_Iio hp]
  field_simp
  ring

end TriInf

/-! ## Regularity -/

/-- The quantile price is `c` when the prices accepted with probability at least `q` form
`Iic c`. -/
theorem quantilePrice_eq_of_setOf_eq_Iic {μ : Measure ℝ} {q c : ℝ}
    (h : {p | q ≤ μ.real (Ici p)} = Iic c) : quantilePrice μ q = c := by
  unfold quantilePrice acceptProb
  rw [h, csSup_Iic]

theorem concaveOn_affine {s : Set ℝ} (hs : Convex ℝ s) (m c : ℝ) :
    ConcaveOn ℝ s (fun q : ℝ => m * q + c) := by
  refine ⟨hs, fun x _ y _ a b _ _ hab => ?_⟩
  simp only [smul_eq_mul]
  have hb : b = 1 - a := by linarith
  subst hb
  nlinarith


/-- The revenue curve of `TRI(∞)` is `1 - s` on `(0, 1]` and `0` at `0`; it is concave on all
of `[0, 1]`, although its limit at `0` is `1`. -/
theorem concaveOn_revenueCurve_triangularInfLaw :
    ConcaveOn ℝ (Icc 0 1) (revenueCurve triangularInfLaw) := by
  have hsurv : ∀ p, triangularInfLaw.real (Ici p) = if p ≤ 0 then 1 else 1 / (p + 1) := by
    intro p
    split_ifs with h
    · rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ,
        triangularInfLaw_real_Iio_of_nonpos h]; ring
    · exact triangularInfLaw_real_Ici (le_of_lt (not_le.mp h))
  have hR : ∀ s, 0 < s → s ≤ 1 → revenueCurve triangularInfLaw s = 1 - s := by
    intro s hs0 hs1
    have hset : {p | s ≤ triangularInfLaw.real (Ici p)} = Iic (1 / s - 1) := by
      ext p
      simp only [mem_ofPred_eq, mem_Iic, hsurv]
      split_ifs with h0
      · refine ⟨fun _ => h0.trans ?_, fun _ => hs1⟩
        rw [sub_nonneg, le_div_iff₀ hs0]; linarith
      · have hp : 0 < p := not_le.mp h0
        rw [le_div_iff₀ (by linarith), le_sub_iff_add_le, le_div_iff₀ hs0]
        constructor <;> intro h <;> nlinarith
    rw [revenueCurve, quantilePrice_eq_of_setOf_eq_Iic hset]
    field_simp
  have hle : ∀ s, 0 ≤ s → s ≤ 1 → revenueCurve triangularInfLaw s ≤ 1 - s := by
    intro s hs0 hs1
    rcases hs0.eq_or_lt with h | h
    · subst h; simp [revenueCurve]
    · exact (hR s h hs1).le
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hz0 : 0 ≤ a * x + b * y := by nlinarith [hx.1, hy.1]
  have hz1 : a * x + b * y ≤ 1 := by nlinarith [hx.2, hy.2]
  rcases hz0.eq_or_lt with hz | hz
  · -- the combination sits at quantile `0`; each weighted term vanishes
    have hax : a * x = 0 := by nlinarith [mul_nonneg ha hx.1, mul_nonneg hb hy.1]
    have hby : b * y = 0 := by nlinarith [mul_nonneg ha hx.1, mul_nonneg hb hy.1]
    have h1 : a * revenueCurve triangularInfLaw x = 0 := by
      rcases mul_eq_zero.mp hax with h | h
      · rw [h, zero_mul]
      · rw [h]; simp [revenueCurve]
    have h2 : b * revenueCurve triangularInfLaw y = 0 := by
      rcases mul_eq_zero.mp hby with h | h
      · rw [h, zero_mul]
      · rw [h]; simp [revenueCurve]
    rw [← hz, h1, h2]; simp [revenueCurve]
  · rw [hR _ hz hz1]
    have h1 := mul_le_mul_of_nonneg_left (hle x hx.1 hx.2) ha
    have h2 := mul_le_mul_of_nonneg_left (hle y hy.1 hy.2) hb
    nlinarith

/-- **`TRI(∞)` is regular.** -/
theorem isRegular_triangularInfLaw : IsRegular triangularInfLaw :=
  concaveOn_revenueCurve_triangularInfLaw.subset Ioc_subset_Icc_self (convex_Ioc 0 1)


end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
