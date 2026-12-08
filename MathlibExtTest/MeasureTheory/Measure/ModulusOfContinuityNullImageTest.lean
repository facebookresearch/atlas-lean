/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import MathlibExt.MeasureTheory.Measure.ModulusOfContinuityNullImage

/-!
# Tests for the inverse-modulus criterion for null images
-/

open MeasureTheory Set
open scoped ENNReal

private theorem lintegral_rpow_Ioc_ne_top_iff (p : ℝ) :
    (∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal (r ^ p)) ≠ ∞ ↔ -1 < p := by
  rw [lintegral_ofReal_ne_top_iff_integrable (by fun_prop) ?_]
  · change IntegrableOn (fun r : ℝ => r ^ p) (Ioc 0 1) ↔ -1 < p
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one,
      intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact Real.rpow_nonneg hr.1.le p

private theorem lintegral_rpow_neg_one_Ioc_eq_top :
    (∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal (r ^ (-1 : ℝ))) = ∞ := by
  by_contra h
  exact lt_irrefl _ ((lintegral_rpow_Ioc_ne_top_iff (-1)).mp h)

-- The critical quadratic modulus in dimension two forces null images.
private theorem volume_range_eq_zero_for_quadratic_modulus
    (A : Set (EuclideanSpace ℝ (Fin 2))) (f : A → ℝ)
    (hf : ∀ x y : A, |f x - f y| ≤ dist x.val y.val ^ 2) :
    volume (range f) = 0 := by
  have hstrict : StrictMonoOn (fun r : ℝ => r ^ 2) (Ici 0) := by
    intro x hx y _ hxy
    exact pow_lt_pow_left₀ hxy hx (by decide)
  have hratio : AntitoneOn (fun r : ℝ => r ^ 2 / r ^ (2 : ℕ)) (Ioi 0) := by
    intro x hx y hy _
    simp only [div_self (pow_ne_zero 2 (ne_of_gt hx)), div_self (pow_ne_zero 2 (ne_of_gt hy)), le_rfl]
  have hintegral : (∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal ((r ^ 2) ^ (-(2 : ℝ)⁻¹))) = ∞ := by
    calc
      _ = ∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal (r ^ (-1 : ℝ)) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr.1.le]
        norm_num
      _ = ∞ := lintegral_rpow_neg_one_Ioc_eq_top
  exact (MeasureTheory.null_image_iff_lintegral_inverse_power_eq_top 2 (by decide)
    (fun r => r ^ 2) (continuous_pow 2).continuousOn (fun r _ => sq_nonneg r)
    hstrict (convexOn_pow 2) (by norm_num) hratio).mpr hintegral A f hf

-- The linear modulus in the same dimension admits an image of positive outer measure.
private theorem exists_positive_image_for_linear_modulus :
    ∃ (A : Set (EuclideanSpace ℝ (Fin 2))) (f : A → ℝ),
      (∀ x y : A, |f x - f y| ≤ dist x.val y.val) ∧ volume (range f) ≠ 0 := by
  have hratio : AntitoneOn (fun r : ℝ => r / r ^ (2 : ℕ)) (Ioi 0) := by
    have hdiv (r : ℝ) (hr : 0 < r) : r / r ^ (2 : ℕ) = r⁻¹ := by
      field_simp [hr.ne']
    intro x hx y hy hxy
    dsimp only
    rw [hdiv x hx, hdiv y hy]
    exact (inv_le_inv₀ hy hx).2 hxy
  have hfinite := (lintegral_rpow_Ioc_ne_top_iff (-(2 : ℝ)⁻¹)).mpr (by norm_num)
  have hnot := mt (MeasureTheory.null_image_iff_lintegral_inverse_power_eq_top 2 (by decide)
    id continuous_id.continuousOn (fun _ hr => hr) (strictMono_id.strictMonoOn _)
    (convexOn_id (convex_Ici _)) rfl hratio).mp hfinite
  push Not at hnot
  exact hnot

-- Standalone counterexample to the criterion with the dimension bound removed.
private theorem not_inverse_modulus_criterion_in_dimension_one :
    ¬ (ContinuousOn (id : ℝ → ℝ) (Ici 0) → (∀ r : ℝ, 0 ≤ r → 0 ≤ id r) →
      StrictMonoOn (id : ℝ → ℝ) (Ici 0) → ConvexOn ℝ (Ici 0) (id : ℝ → ℝ) →
      id (0 : ℝ) = 0 → AntitoneOn (fun r : ℝ => id r / r ^ (1 : ℕ)) (Ioi 0) →
      ((∀ (A : Set (EuclideanSpace ℝ (Fin 1))) (f : A → ℝ),
        (∀ x y : A, |f x - f y| ≤ id (dist x.val y.val)) → volume (range f) = 0) ↔
      (∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal ((id r) ^ (-(1 : ℝ)⁻¹))) = ∞)) := by
  intro h
  have hratio : AntitoneOn (fun r : ℝ => id r / r ^ (1 : ℕ)) (Ioi 0) := by
    intro x hx y hy _
    simp only [id_eq, pow_one, div_self (ne_of_gt hx), div_self (ne_of_gt hy), le_rfl]
  have hintegral : (∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal ((id r) ^ (-(1 : ℝ)⁻¹))) = ∞ := by
    simpa only [id_eq, inv_one] using lintegral_rpow_neg_one_Ioc_eq_top
  let A : Set (EuclideanSpace ℝ (Fin 1)) := univ
  let f : A → ℝ := fun x => x.val 0
  have hf (x y : A) : |f x - f y| ≤ id (dist x.val y.val) := by
    simpa only [f, id_eq, Real.dist_eq] using PiLp.dist_apply_le x.val y.val (0 : Fin 1)
  have hrange : range f = univ := range_eq_univ.mpr fun z =>
    ⟨⟨WithLp.toLp 2 (fun _ : Fin 1 => z), mem_univ _⟩, rfl⟩
  have hnull := (h continuous_id.continuousOn (fun _ hr => hr) (strictMono_id.strictMonoOn _)
    (convexOn_id (convex_Ici _)) rfl hratio).mpr hintegral A f hf
  rw [hrange, Real.volume_univ] at hnull
  exact ENNReal.top_ne_zero hnull

-- Standalone counterexample using Lean's convention that zero to a negative power is zero.
private theorem not_inverse_modulus_criterion_without_strictMono :
    ¬ (∀ ω : ℝ → ℝ, ContinuousOn ω (Ici 0) → (∀ r, 0 ≤ r → 0 ≤ ω r) →
      ConvexOn ℝ (Ici 0) ω → ω 0 = 0 → AntitoneOn (fun r => ω r / r ^ (2 : ℕ)) (Ioi 0) →
      ((∀ (A : Set (EuclideanSpace ℝ (Fin 2))) (f : A → ℝ),
        (∀ x y : A, |f x - f y| ≤ ω (dist x.val y.val)) → volume (range f) = 0) →
      (∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal ((ω r) ^ (-(2 : ℝ)⁻¹))) = ∞)) := by
  intro h
  have hnull (A : Set (EuclideanSpace ℝ (Fin 2))) (f : A → ℝ)
      (hf : ∀ x y : A, |f x - f y| ≤ 0) : volume (range f) = 0 := by
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · apply measure_mono_null (t := ∅) _ measure_empty
      rintro _ ⟨x, rfl⟩
      exact False.elim x.property
    apply measure_mono_null _ (measure_singleton (f ⟨a, ha⟩))
    rintro _ ⟨x, rfl⟩
    exact mem_singleton_iff.mpr
      (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (hf x ⟨a, ha⟩) (abs_nonneg _))))
  have hzero := h (fun _ => 0) continuous_const.continuousOn (fun _ _ => le_rfl)
    (convexOn_const 0 (convex_Ici 0)) rfl (by simp [antitoneOn_const]) hnull
  simp [Real.zero_rpow (by norm_num : (-(2 : ℝ)⁻¹) ≠ 0)] at hzero
