/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Demography.AgingRateComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Constant physiological-age hazards and exact finite-speed checks

A constant physiological-age hazard `b` still gives a chronological division
rate `v*b`. This is not the different model with constant chronological rate.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, §2.2 and Example after Theorem 4.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Domains.Biology.Demography.AgingRateVariability

/-- A positive constant physiological-age hazard on the unbounded age domain.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, example following Theorem 4. -/
noncomputable def constantHazard (b : ℝ) (hb : 0 < b) : Hazard where
  last := none
  rate _ := b
  last_pos _ h := by cases h
  nonneg _ _ := hb.le
  continuousOn := continuousOn_const
  divergent := by
    change Tendsto (accumulated fun _ => b) atTop atTop
    have h : (accumulated fun _ => b) = (fun a : ℝ => b * a) := by
      funext a
      simp [accumulated, intervalIntegral.integral_const, mul_comm]
    rw [h]
    exact tendsto_id.const_mul_atTop hb

/-- A constant hazard gives the exponential distribution of physiological division ages.

Derived here by comparing the two Lebesgue densities.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, example following Theorem 4. -/
theorem constant_divisionLaw (b : ℝ) (hb : 0 < b) :
    divisionLaw (constantHazard b hb) = expMeasure b := by
  unfold divisionLaw expMeasure gammaMeasure
  congr 1
  funext a
  change ENNReal.ofReal (divisionDensity none (fun _ => b) a) = exponentialPDF b a
  rw [exponentialPDF_eq]
  simp [divisionDensity, ageDomain, survival, accumulated, intervalIntegral.integral_const,
    Set.indicator_apply, mul_comm]

/-- At fixed speed `v>0`, the age transform for `b>0` is `b v / (b v + λ)`.

Derived here from the exponential age law and its Laplace transform.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eq. (10) and example after Theorem 4. -/
theorem constant_ageTransform (b growth v : ℝ) (hb : 0 < b) (hGrowth : 0 ≤ growth) (hv : 0 < v) :
    ageTransform (constantHazard b hb) growth v = b * v / (b * v + growth) := by
  have he : (fun a => discountAt growth a v) =
      (fun a : ℝ => Real.exp (-(growth / v) * id a)) := by
    funext a
    unfold discountAt
    congr 1
    simp only [id_eq]
    ring
  unfold ageTransform
  rw [constant_divisionLaw, he]
  change mgf id (gammaMeasure 1 b) (-(growth / v)) = _
  rw [mgf_gammaMeasure_of_lt one_pos hb (by linarith [div_nonneg hGrowth hv.le]), Real.rpow_one]
  have hden : b * v + growth ≠ 0 := (add_pos_of_pos_of_nonneg (mul_pos hb hv) hGrowth).ne'
  have hden' : b - -(growth / v) ≠ 0 := by linarith [div_nonneg hGrowth hv.le]
  field_simp [hv.ne', hden, hden']
  ring

/-- A fixed positive speed and constant hazard solve the reference characteristic
exactly at `λ=bv`. This equation has no extra zero-rate solution in its domain.

Derived here by normalizing the age transform to one half.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eq. (10), constant-hazard example. -/
theorem constant_reference_root (b growth v : ℝ) (hb : 0 < b) (hGrowth : 0 ≤ growth) (hv : 0 < v) :
    2 * ageTransform (constantHazard b hb) growth v = 1 ↔ growth = b * v := by
  rw [constant_ageTransform b growth v hb hGrowth hv, ← mul_div_assoc,
    div_eq_iff (add_pos_of_pos_of_nonneg (mul_pos hb hv) hGrowth).ne']
  constructor <;> intro h <;> linarith

/-- The fixed-speed characteristic for a positive constant age hazard has its
positive Malthus root at `b*v`, now stated using the actual Dirac speed law.

Derived here by evaluating the characteristic of the normalized exponential
age law; speeds zero and division before birth are not used.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eq. (10), constant-hazard example. -/
theorem constant_malthus_dirac (b v growth : ℝ) (hb : 0 < b) (hv : 0 < v) :
    IsMalthus (constantHazard b hb) (Measure.dirac v) growth ↔ growth = b * v := by
  let inst : IsProbabilityMeasure (divisionLaw (constantHazard b hb)) := by
    rw [constant_divisionLaw]
    exact isProbabilityMeasure_expMeasure hb
  have ha : ∀ᵐ a ∂(divisionLaw (constantHazard b hb)), 0 ≤ a := by
    rw [constant_divisionLaw, ae_iff]
    simp only [not_le]
    change (expMeasure b) (Iio 0) = 0
    unfold expMeasure gammaMeasure
    rw [withDensity_apply _ measurableSet_Iio]
    exact lintegral_gammaPDF_of_nonpos le_rfl
  constructor
  · rintro ⟨hg, hroot⟩
    rw [characteristic_dirac _ growth v hg.le hv ha] at hroot
    exact (constant_reference_root b growth v hb hg.le hv).mp hroot
  · rintro rfl
    refine ⟨mul_pos hb hv, ?_⟩
    rw [characteristic_dirac _ _ v (mul_pos hb hv).le hv ha]
    exact (constant_reference_root b _ v hb (mul_pos hb hv).le hv).mpr rfl

/-- The constant-hazard root for two equally likely positive speeds is their
geometric mean times the hazard. This check uses a speed measure with atoms,
not the continuous-density assumption of the source's comparison.

Derived here by clearing the two positive denominators.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eq. (11), constant-hazard example. -/
theorem twoSpeed_constant_root (b growth u v : ℝ) (hb : 0 < b) (hg : 0 ≤ growth)
    (hu : 0 < u) (hv : 0 < v) :
    ageTransform (constantHazard b hb) growth u + ageTransform (constantHazard b hb) growth v = 1 ↔
      growth = b * Real.sqrt (u * v) := by
  rw [constant_ageTransform b growth u hb hg hu, constant_ageTransform b growth v hb hg hv]
  have h₁ := (add_pos_of_pos_of_nonneg (mul_pos hb hu) hg).ne'
  have h₂ := (add_pos_of_pos_of_nonneg (mul_pos hb hv) hg).ne'
  have hsq : (b * Real.sqrt (u * v)) ^ 2 = (b * u) * (b * v) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hu.le hv.le)]
    ring
  have hp : 0 < b * Real.sqrt (u * v) := mul_pos hb (Real.sqrt_pos.mpr (mul_pos hu hv))
  constructor
  · intro h
    field_simp [h₁, h₂] at h
    have hsq' : growth ^ 2 = (b * Real.sqrt (u * v)) ^ 2 := by nlinarith
    nlinarith [mul_pos (show 0 < growth + b * Real.sqrt (u * v) by linarith)
      (show 0 < (1 : ℝ) from one_pos)]
  · rintro rfl
    field_simp [h₁, h₂]
    nlinarith [Real.sq_sqrt (mul_nonneg hu.le hv.le)]

end Domains.Biology.Demography.AgingRateVariability
