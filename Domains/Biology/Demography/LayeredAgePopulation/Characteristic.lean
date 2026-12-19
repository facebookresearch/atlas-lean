/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Demography.LayeredAgePopulation.Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Characteristic roots for constant hazards and comparison of roots -/

open Finset MeasureTheory Set

@[expose] public section

namespace Domains.Biology.Demography.LayeredAgePopulation

variable {n : ℕ} (M : Parameters n)

/-- If the division hazard is constant on nonnegative ages, the lifetime survival function
is exponential on that half-line.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, Definition 3 and Hypothesis 15](https://arxiv.org/abs/1712.05372v1). -/
theorem survival_of_const (j : Fin (n + 1)) {b a : ℝ}
    (hb : ∀ s ≥ 0, M.rate j s = b) (ha : 0 ≤ a) : survival M j a = Real.exp (-b * a) := by
  have h : (∫ s in 0..a, M.rate j s) = ∫ _s in 0..a, b := by
    refine intervalIntegral.integral_congr fun s hs => hb s ?_
    rw [uIcc_of_le ha] at hs
    exact hs.1
  rw [survival, h, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  congr 1
  ring

private theorem discounted_density_of_const (j : Fin (n + 1)) {b r a : ℝ}
    (hb : ∀ s ≥ 0, M.rate j s = b) (ha : 0 ≤ a) :
    Real.exp (-r * a) * divisionDensity M j a = b * Real.exp (-(b + r) * a) := by
  rw [divisionDensity, hb a ha, survival_of_const M j hb ha]
  calc
    _ = b * (Real.exp (-r * a) * Real.exp (-b * a)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- For any real constant `b` on the age half-line and any `r > −b`, the transform is
`b / (b + r)`. When `b > 0`, this is the transform of an exponential lifetime, the
exponential generation-interval case of Euler–Lotka.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, Definitions 3–4 and Hypothesis 15](https://arxiv.org/abs/1712.05372v1).

The rational transform is derived here by integrating the exponential density. -/
theorem transform_of_const (j : Fin (n + 1)) {b r : ℝ}
    (hb : ∀ s ≥ 0, M.rate j s = b) (hr : -b < r) : transform M j r = b / (b + r) := by
  unfold transform
  have hcoef : -(b + r) < 0 := by linarith
  calc
    _ = ∫ a in Ioi 0, b * Real.exp (-(b + r) * a) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
      exact discounted_density_of_const M j hb (le_of_lt ha)
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_Ioi hcoef, mul_zero, Real.exp_zero,
        neg_div_neg_eq]
      simp only [div_eq_mul_inv, one_mul]

/-- With a constant positive hazard, the reciprocal lifetime transform is the existing
Euler–Lotka reproductive number of an exponential waiting time.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, Definitions 3–4 and Hypothesis 15](https://arxiv.org/abs/1712.05372v1).

The identification with Atlas's Euler–Lotka interface is derived here. -/
theorem eulerLotka_of_const (j : Fin (n + 1)) {b r : ℝ}
    (hb : ∀ s ≥ 0, M.rate j s = b) (hbpos : 0 < b) (hr : -b < r) :
    (transform M j r)⁻¹ =
      MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber
        (ProbabilityTheory.expMeasure b) r := by
  have hr' : -1 < r * b⁻¹ := by
    rw [← div_eq_mul_inv, lt_div_iff₀ hbpos]
    linarith
  rw [transform_of_const M j hb hr, inv_div]
  have hE := MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber_expMeasure
    (T := b⁻¹) (inv_pos.mpr hbpos) hr'
  rw [inv_inv] at hE
  rw [hE, div_eq_mul_inv, add_mul, mul_inv_cancel₀ hbpos.ne']

/-- On the domain of finite transforms with positive division hazard, the layer transform
is strictly decreasing.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, Remark 5](https://arxiv.org/abs/1712.05372v1). -/
theorem transform_lt_of_lt (j : Fin (n + 1)) (hb : ∀ a > 0, 0 < M.rate j a) {r s : ℝ}
    (hrs : r < s)
    (hr : IntegrableOn (fun a => Real.exp (-r * a) * divisionDensity M j a) (Ioi 0))
    (hs : IntegrableOn (fun a => Real.exp (-s * a) * divisionDensity M j a) (Ioi 0)) :
    transform M j s < transform M j r := by
  let f (a : ℝ) := Real.exp (-r * a) * divisionDensity M j a
  let g (a : ℝ) := Real.exp (-s * a) * divisionDensity M j a
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hpt : ∀ a > 0, 0 < f a - g a := by
    intro a ha
    apply sub_pos.mpr
    have hd : 0 < divisionDensity M j a := mul_pos (hb a ha) (Real.exp_pos _)
    exact mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (by nlinarith)) hd
  have hae : 0 ≤ᵐ[μ] (fun a => f a - g a) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with a ha
    exact (hpt a ha).le
  have hμ : 0 < μ (Function.support (fun a => f a - g a)) := by
    have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun a => f a - g a) :=
      fun a ha => (hpt a ha).ne'
    have hone : 0 < μ (Ioi 0) := by simp [μ, Measure.restrict_apply, measurableSet_Ioi]
    exact hone.trans_le (measure_mono hsub)
  have hdiff : Integrable (fun a => f a - g a) μ := hr.sub hs
  have hpos := (integral_pos_iff_support_of_nonneg_ae hae hdiff).mpr hμ
  rw [integral_sub hr hs] at hpos
  exact sub_pos.mp hpos

/-- Increasing the Laplace parameter preserves finiteness: on positive ages the extra
exponential discount is bounded by one.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, Remark 5](https://arxiv.org/abs/1712.05372v1).

This integrability comparison is derived here. -/
theorem integrable_discount_of_le (j : Fin (n + 1)) {r s : ℝ} (hrs : r ≤ s)
    (hr : IntegrableOn (fun a => Real.exp (-r * a) * divisionDensity M j a) (Ioi 0)) :
    IntegrableOn (fun a => Real.exp (-s * a) * divisionDensity M j a) (Ioi 0) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let f (a : ℝ) := Real.exp ((r - s) * a)
  have hf : Continuous f := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hb : ∀ᵐ a ∂μ, ‖f a‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with a ha
    change ‖Real.exp ((r - s) * a)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_zero, Real.exp_le_exp]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hrs) ha.le
  have hprod := hr.bdd_mul hf.measurable.aestronglyMeasurable hb
  apply hprod.congr
  exact ae_of_all _ fun a => by
    change Real.exp ((r - s) * a) * (Real.exp (-r * a) * divisionDensity M j a) = _
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring

/-- An isolated layer has at most one finite Euler–Lotka root.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, Definition 4 and Remark 5](https://arxiv.org/abs/1712.05372v1).

Uniqueness is derived here from strict monotonicity on the finite domain. -/
theorem intrinsic_unique (j : Fin (n + 1)) (hb : ∀ a > 0, 0 < M.rate j a) {r s : ℝ}
    (hr : IsIntrinsicRate M j r) (hs : IsIntrinsicRate M j s) : r = s := by
  have hne : 2 * stay M j ≠ 0 := by
    intro h
    have hr' := hr.2
    rw [h, zero_mul] at hr'
    exact zero_ne_one hr'
  have heq : transform M j r = transform M j s :=
    mul_left_cancel₀ hne (hr.2.trans hs.2.symm)
  rcases lt_trichotomy r s with h | h | h
  · exact ((transform_lt_of_lt M j hb h hr.1 hs.1).ne heq.symm).elim
  · exact h
  · exact ((transform_lt_of_lt M j hb h hs.1 hr.1).ne heq).elim

/-- A positive constant hazard `b` and positive resident probability have intrinsic rate
`(2 p_S − 1) b`. The displayed rate is the unique integrable root.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, Hypothesis/Definition 4 and the discussion after (8)](https://arxiv.org/abs/1712.05372v1).

The closed form is derived here from the exponential lifetime transform. -/
theorem intrinsic_of_const (j : Fin (n + 1)) {b : ℝ} (hb : ∀ s ≥ 0, M.rate j s = b)
    (hbpos : 0 < b) (hp : 0 < stay M j) (s : ℝ) :
    IsIntrinsicRate M j s ↔ s = (2 * stay M j - 1) * b := by
  let r := (2 * stay M j - 1) * b
  have hcoef : 0 < b + r := by
    dsimp [r]
    nlinarith [mul_pos hp hbpos]
  have ht : transform M j r = b / (b + r) := transform_of_const M j hb (by linarith)
  have hint : IntegrableOn (fun a => Real.exp (-r * a) * divisionDensity M j a) (Ioi 0) := by
    have hh := (integrableOn_exp_mul_Ioi (by linarith : -(b + r) < 0) 0).const_mul b
    apply hh.congr
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with a ha
    exact (discounted_density_of_const M j hb (le_of_lt ha)).symm
  have hroot : 2 * stay M j * transform M j r = 1 := by
    rw [ht, ← mul_div_assoc, div_eq_iff hcoef.ne']
    dsimp [r]
    ring
  refine ⟨fun hs => ?_, fun hs => hs.symm ▸ ⟨hint, hroot⟩⟩
  have hdiff : transform M j r = transform M j s := by
    apply mul_left_cancel₀ (by positivity : (2 * stay M j) ≠ 0)
    rw [hroot, hs.2]
  have hpos (a : ℝ) (ha : 0 < a) : 0 < M.rate j a := hb a ha.le ▸ hbpos
  rcases lt_trichotomy s r with h | h | h
  · exact ((transform_lt_of_lt M j hpos h hs.1 hint).ne hdiff).elim
  · exact h
  · exact ((transform_lt_of_lt M j hpos h hint hs.1).ne hdiff.symm).elim

/-- Among the finite real boundary roots, the unique maximizing intrinsic rate is the
largest singular parameter of the characteristic matrix. This uses triangularity and the
scalar Euler–Lotka equations, without an irreducibility assumption on the layer graph.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, Hypothesis/Definition 7 and §3.1, (11)](https://arxiv.org/abs/1712.05372v1).

The greatest-root formulation is derived here. -/
theorem greatest_characteristic_root (hM : Admissible M)
    (growth : Fin (n + 1) → ℝ) (c : Fin (n + 1))
    (hgrowth : ∀ j, IsIntrinsicRate M j (growth j)) (hc : IsLeading growth c) :
    IsGreatest {r : ℝ | (∀ j, IntegrableOn
      (fun a => Real.exp (-r * a) * divisionDensity M j a) (Ioi 0)) ∧
      (characteristicMatrix M r).det = 0} (growth c) := by
  have hmax (j : Fin (n + 1)) : growth j ≤ growth c := by
    by_cases h : j = c
    · exact le_of_eq (congrArg growth h)
    · exact (hc j h).le
  have hi (j : Fin (n + 1)) : IntegrableOn
      (fun a => Real.exp (-growth c * a) * divisionDensity M j a) (Ioi 0) :=
    integrable_discount_of_le M j (hmax j) (hgrowth j).1
  refine ⟨⟨hi, (det_characteristic_eq_zero_iff M _ hi).mpr ⟨c, hgrowth c⟩⟩, ?_⟩
  rintro s ⟨his, hs⟩
  obtain ⟨j, hj⟩ := (det_characteristic_eq_zero_iff M s his).mp hs
  have heq := intrinsic_unique M j (fun a ha =>
    (hM.lower_pos j).trans_le (hM.rate_bounds j a ha.le).1) hj (hgrowth j)
  exact heq ▸ hmax j

end Domains.Biology.Demography.LayeredAgePopulation
