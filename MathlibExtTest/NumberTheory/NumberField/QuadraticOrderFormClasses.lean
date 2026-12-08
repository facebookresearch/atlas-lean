/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticOrderFormClasses

/-!
# Tests for the class number of `ℤ + f𝒪_K` as a Gauss class number
-/

set_option autoImplicit false

@[expose] public section

namespace QuadraticOrderFormClassesTest

/-- The Gauss class number of discriminant `-4` is `1` (checked by kernel reduction; the
definition of `MetaMathlibExt.gaussClassNumber` is not exposed to the elaborator). -/
theorem gaussClassNumber_neg_four : MetaMathlibExt.gaussClassNumber (-4) = 1 := by
  decide +kernel

/-- The Gauss class number of discriminant `-16` is `1` (checked by kernel reduction). -/
theorem gaussClassNumber_neg_sixteen : MetaMathlibExt.gaussClassNumber (-16) = 1 := by
  decide +kernel

variable {K : Type*} [Field K] [NumberField K]

/-- If `𝒪_K = ℤ + ℤ(-4 + δ)/2` with `δ² = -4` and `σ δ = 2i`, then the order `ℤ + 2𝒪_K` (of
discriminant `-16`) has class number `1`. -/
example (σ : K →+* ℂ) {δ : K} (hδ : δ ^ 2 = -4)
    (hσ : σ δ = Complex.I * (Real.sqrt |((-4 : ℤ) : ℝ)| : ℂ))
    (h𝒪 : ∀ x : K, x ∈ integralClosure ℤ K ↔ ∃ a b : ℤ, x = a + b * (((-4 : ℤ) + δ) / 2)) :
    Nat.card (ClassGroup (NumberField.orderOfConductor K 2)) = 1 := by
  rw [NumberField.natCard_classGroup_orderOfConductor_eq_gaussClassNumber (by norm_num) σ
    (by rw [hδ]; norm_num) hσ h𝒪 2 (by norm_num)]
  exact gaussClassNumber_neg_sixteen

/-- Under the same hypotheses the ring of integers has class number `1`. -/
example (σ : K →+* ℂ) {δ : K} (hδ : δ ^ 2 = -4)
    (hσ : σ δ = Complex.I * (Real.sqrt |((-4 : ℤ) : ℝ)| : ℂ))
    (h𝒪 : ∀ x : K, x ∈ integralClosure ℤ K ↔ ∃ a b : ℤ, x = a + b * (((-4 : ℤ) + δ) / 2)) :
    Nat.card (ClassGroup (integralClosure ℤ K)) = 1 := by
  rw [NumberField.natCard_classGroup_integralClosure_eq_gaussClassNumber (by norm_num) σ
    (by rw [hδ]; norm_num) hσ h𝒪]
  exact gaussClassNumber_neg_four

/-- The general statement, for any conductor `f`. -/
example {D : ℤ} (hD : D < 0) (σ : K →+* ℂ) {δ : K} (hδ : δ ^ 2 = D)
    (hσ : σ δ = Complex.I * (Real.sqrt |(D : ℝ)| : ℂ))
    (h𝒪 : ∀ x : K, x ∈ integralClosure ℤ K ↔ ∃ a b : ℤ, x = a + b * ((D + δ) / 2))
    (f : ℕ) (hf : 0 < f) :
    Nat.card (ClassGroup (NumberField.orderOfConductor K f)) =
      MetaMathlibExt.gaussClassNumber ((f : ℤ) ^ 2 * D) :=
  NumberField.natCard_classGroup_orderOfConductor_eq_gaussClassNumber hD σ hδ hσ h𝒪 f hf

#check @NumberField.natCard_classGroup_orderOfConductor_eq_gaussClassNumber
#check @NumberField.natCard_classGroup_integralClosure_eq_gaussClassNumber

end QuadraticOrderFormClassesTest
