/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.BretagnolleHuber

@[expose] public section

/-!
# Tests for the Bretagnolle–Huber inequality

* Equal laws: the divergence is `0` and the bound reads `1/2 ≤ P(A) + P(Aᶜ)`.
* Two distinct point masses on `Bool` with the event `{false}`: both error probabilities are `0`,
  so the inequality forces the divergence to be infinite.
* For a finite divergence, the bound with the real exponential.
-/

open MeasureTheory InformationTheory
open scoped ENNReal

namespace MathlibExtTest.InformationTheory.BretagnolleHuber

/-- For equal laws the divergence is `0`, and the bound reads `1/2 ≤ P(A) + P(Aᶜ)`. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {A : Set Ω}
    (hA : MeasurableSet A) : (2⁻¹ : ℝ≥0∞) ≤ P A + P Aᶜ := by
  simpa [klDiv_self] using inv_two_mul_exp_neg_klDiv_le_measure_add_measure_compl P P hA

/-- Two distinct point masses: the test `{false}` makes no error, so the divergence is
infinite. -/
example : klDiv (Measure.dirac true) (Measure.dirac false) = ∞ := by
  have h := inv_two_mul_exp_neg_klDiv_le_measure_add_measure_compl (Measure.dirac true)
    (Measure.dirac false) (measurableSet_singleton false)
  simp [Measure.dirac_apply'] at h
  simpa [EReal.exp_eq_zero_iff] using h

/-- For a finite divergence, `P(A) + Q(Aᶜ) ≥ ½ exp(-D(P ‖ Q))` with the real exponential. -/
example {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hD : klDiv P Q ≠ ∞) {A : Set Ω} (hA : MeasurableSet A) :
    2⁻¹ * ENNReal.ofReal (Real.exp (-(klDiv P Q).toReal)) ≤ P A + Q Aᶜ := by
  have h := inv_two_mul_exp_neg_klDiv_le_measure_add_measure_compl P Q hA
  rwa [← EReal.coe_ennreal_toReal hD, ← EReal.coe_neg, EReal.exp_coe] at h

end MathlibExtTest.InformationTheory.BretagnolleHuber
