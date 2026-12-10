/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.InverseGamma
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Exponential

@[expose] public section

/-!
# Tests for the inverse-gamma law and its truncation

The examples unfold `invGammaMeasure` and `truncInvGammaMeasure`. With shape `1` and rate `2` the
gamma law is the exponential law of rate `2`, so the inverse-gamma mass of `[1, ∞)` is the
exponential mass `1 - e^(-2)` of `(0, 1]`, not the mass `e^(-2)` of `[1, ∞)` itself; the shape and
the rate differ, so a swap of the two is visible.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace MathlibExtTest.Probability.Distributions.InverseGamma

/-- **Reciprocals at least one.** A real number has reciprocal at least `1` exactly when it lies in
`(0, 1]`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
theorem preimage_inv_Ici_one : (fun x : ℝ => x⁻¹) ⁻¹' Ici 1 = Ioc 0 1 := by
  ext x
  simp only [mem_preimage, mem_Ici, mem_Ioc]
  constructor
  · intro h
    have hx : 0 < x := inv_pos.mp (one_pos.trans_le h)
    exact ⟨hx, (one_le_inv₀ hx).mp h⟩
  · rintro ⟨hx, h⟩
    exact (one_le_inv₀ hx).mpr h

/-- **A bound on `e^(-2)`.** The number `e^(-2)` is less than `1 / 2`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
theorem exp_neg_two_lt_half : exp (-2) < 1 / 2 := by
  have h := add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)
  rw [exp_neg]
  rw [inv_lt_comm₀ (exp_pos 2) (by norm_num)]
  linarith

/-- Direct unfolding: the inverse-gamma mass of `[1, ∞)` with shape `1` and rate `2` is the
exponential-law mass `1 - e^(-2)` of `(0, 1]`. -/
example : invGammaMeasure 1 2 (Ici 1) = ENNReal.ofReal (1 - exp (-2)) := by
  have hP : IsProbabilityMeasure (gammaMeasure 1 2) :=
    isProbabilityMeasure_gammaMeasure one_pos two_pos
  rw [invGammaMeasure, Measure.map_apply measurable_inv measurableSet_Ici, preimage_inv_Ici_one,
    ← measure_cdf (μ := gammaMeasure 1 2), StieltjesFunction.measure_Ioc]
  change ENNReal.ofReal (cdf (expMeasure 2) 1 - cdf (expMeasure 2) 0) = _
  rw [cdf_expMeasure_eq two_pos, cdf_expMeasure_eq two_pos]
  norm_num

/-- The inverse-gamma mass of `[1, ∞)` is not the gamma mass `e^(-2)` of `[1, ∞)` itself. -/
example : invGammaMeasure 1 2 (Ici 1) ≠ ENNReal.ofReal (exp (-2)) := by
  have hP : IsProbabilityMeasure (gammaMeasure 1 2) :=
    isProbabilityMeasure_gammaMeasure one_pos two_pos
  rw [invGammaMeasure, Measure.map_apply measurable_inv measurableSet_Ici, preimage_inv_Ici_one,
    ← measure_cdf (μ := gammaMeasure 1 2), StieltjesFunction.measure_Ioc]
  change ENNReal.ofReal (cdf (expMeasure 2) 1 - cdf (expMeasure 2) 0) ≠ _
  rw [cdf_expMeasure_eq two_pos, cdf_expMeasure_eq two_pos]
  norm_num
  have h := exp_neg_two_lt_half
  rw [ENNReal.ofReal_eq_ofReal_iff (by linarith) (exp_pos _).le]
  linarith

/-- Direct unfolding: negative numbers get inverse-gamma mass `0` (their reciprocals are negative,
where the gamma density vanishes). -/
example : invGammaMeasure 3 2 (Iio 0) = 0 := by
  rw [invGammaMeasure, Measure.map_apply measurable_inv measurableSet_Iio]
  have hpre : (fun x : ℝ => x⁻¹) ⁻¹' Iio 0 = Iio 0 := by
    ext x
    simp
  rw [hpre, gammaMeasure, withDensity_apply _ measurableSet_Iio]
  exact lintegral_gammaPDF_of_nonpos le_rfl

/-- The inverse-gamma law with shape `3` and rate `2` is a probability measure. -/
example : IsProbabilityMeasure (invGammaMeasure 3 2) :=
  isProbabilityMeasure_invGammaMeasure (by norm_num) (by norm_num)

/-- The mass of `[1, 2]` is the gamma mass of `[1/2, 1]`. -/
example : invGammaMeasure 3 2 (Icc 1 2) = gammaMeasure 3 2 (Icc (1 / 2) 1) := by
  rw [invGammaMeasure_Icc 3 2 one_pos one_le_two]
  norm_num

/-- **The test interval has positive inverse-gamma mass.** With shape `1` and rate `2`, the
interval `[1, 2]` has nonzero mass.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.4
("Prior setting"), doi:10.1093/bioinformatics/btq725. -/
theorem invGamma_Icc_ne_zero : invGammaMeasure 1 2 (Icc 1 2) ≠ 0 :=
  (invGammaMeasure_Icc_pos one_pos two_pos one_pos one_lt_two).ne'

/-- **The test interval has finite inverse-gamma mass.** With shape `1` and rate `2`, the
interval `[1, 2]` has finite mass.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.4
("Prior setting"), doi:10.1093/bioinformatics/btq725. -/
theorem invGamma_Icc_ne_top : invGammaMeasure 1 2 (Icc 1 2) ≠ ∞ := by
  have := isProbabilityMeasure_invGammaMeasure one_pos two_pos
  exact measure_ne_top _ _

/-- Direct unfolding: the truncated law gives its whole interval `[1, 2]` mass `1`. -/
example : truncInvGammaMeasure 1 2 1 2 (Icc 1 2) = 1 := by
  rw [truncInvGammaMeasure, cond_apply measurableSet_Icc, inter_self,
    ENNReal.inv_mul_cancel invGamma_Icc_ne_zero invGamma_Icc_ne_top]

/-- Direct unfolding: the truncated law gives no mass to `(2, 3]`, just past the interval. -/
example : truncInvGammaMeasure 1 2 1 2 (Ioc 2 3) = 0 := by
  rw [truncInvGammaMeasure, cond_apply measurableSet_Icc]
  have h : Icc (1 : ℝ) 2 ∩ Ioc 2 3 = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_Ioc, mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, h2⟩, h3, _⟩
    linarith
  rw [h, measure_empty, mul_zero]

/-- Direct unfolding: the truncated law gives no mass to `[1/2, 1)`, just before the interval. -/
example : truncInvGammaMeasure 1 2 1 2 (Ico (1 / 2) 1) = 0 := by
  rw [truncInvGammaMeasure, cond_apply measurableSet_Icc]
  have h : Icc (1 : ℝ) 2 ∩ Ico (1 / 2) 1 = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_Ico, mem_empty_iff_false, iff_false]
    rintro ⟨⟨h1, _⟩, _, h4⟩
    linarith
  rw [h, measure_empty, mul_zero]

/-- The untruncated law gives mass to `[3, ∞)` (its reciprocals `(0, 1/3]`), unlike the truncated
law. -/
example : invGammaMeasure 1 2 (Ici 3) ≠ 0 ∧ truncInvGammaMeasure 1 2 1 2 (Ici 3) = 0 := by
  constructor
  · have hP : IsProbabilityMeasure (gammaMeasure 1 2) :=
      isProbabilityMeasure_gammaMeasure one_pos two_pos
    have hpre : (fun x : ℝ => x⁻¹) ⁻¹' Ici 3 = Ioc 0 (1 / 3) := by
      ext x
      simp only [mem_preimage, mem_Ici, mem_Ioc]
      rw [show (1 : ℝ) / 3 = 3⁻¹ by norm_num]
      constructor
      · intro h
        have hx : 0 < x := inv_pos.mp ((show (0 : ℝ) < 3 by norm_num).trans_le h)
        exact ⟨hx, (le_inv_comm₀ (by norm_num) hx).mp h⟩
      · rintro ⟨hx, h⟩
        exact (le_inv_comm₀ (by norm_num) hx).mpr h
    rw [invGammaMeasure, Measure.map_apply measurable_inv measurableSet_Ici, hpre,
      ← measure_cdf (μ := gammaMeasure 1 2), StieltjesFunction.measure_Ioc]
    change ENNReal.ofReal (cdf (expMeasure 2) (1 / 3) - cdf (expMeasure 2) 0) ≠ 0
    rw [cdf_expMeasure_eq two_pos, cdf_expMeasure_eq two_pos]
    norm_num
  · rw [truncInvGammaMeasure, cond_apply measurableSet_Icc]
    have h : Icc (1 : ℝ) 2 ∩ Ici 3 = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_Icc, mem_Ici, mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, h2⟩, h3⟩
      linarith
    rw [h, measure_empty, mul_zero]

/-- The truncated law with `0 < 1 < 2` is a probability measure carried by `[1, 2]`. -/
example : IsProbabilityMeasure (truncInvGammaMeasure 1 2 1 2) ∧
    ∀ᵐ v ∂truncInvGammaMeasure 1 2 1 2, v ∈ Icc 1 2 :=
  ⟨isProbabilityMeasure_truncInvGammaMeasure one_pos two_pos one_pos one_lt_two,
    ae_mem_truncInvGammaMeasure 1 2 1 2⟩

/-- Direct unfolding with shape `3`: the inverse-gamma mass of `[1, ∞)` is the gamma mass of
`(0, 1]` for the same shape `3` and rate `2`. -/
example : invGammaMeasure 3 2 (Ici 1) = gammaMeasure 3 2 (Ioc 0 1) := by
  rw [invGammaMeasure, Measure.map_apply measurable_inv measurableSet_Ici, preimage_inv_Ici_one]

end MathlibExtTest.Probability.Distributions.InverseGamma
