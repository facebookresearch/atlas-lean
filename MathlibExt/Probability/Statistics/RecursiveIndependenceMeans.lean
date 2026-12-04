/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Independence.Integration

/-!
# Class-mean differences imply marginal dependence

Eq. (1) of Nilsson, Peña, Björkegren and Tegnér, BMC Bioinformatics 8 (2007), 150,
defines a univariate effect by
*different conditional means* in two classes. It is sufficient, not necessary, for marginal
dependence. In particular this definition need not equal the target of an omnibus first-round
independence test.
-/

@[expose] public section

namespace MathlibExt.Probability.RecursiveIndependence

open MeasureTheory ProbabilityTheory

/-- If both binary classes have positive mass and their conditional means of an integrable
real observation differ, the observation and label are marginally dependent. -/
theorem not_indepFun_of_classMean_ne {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (Y : Ω → Bool)
    (hx : Integrable X μ) (hy : Measurable Y) (hpos : ∀ b, 0 < μ.real (Y ⁻¹' {b}))
    (hmean : (∫ ω in Y ⁻¹' {true}, X ω ∂μ) / μ.real (Y ⁻¹' {true}) ≠
      (∫ ω in Y ⁻¹' {false}, X ω ∂μ) / μ.real (Y ⁻¹' {false})) : ¬ IndepFun X Y μ := by
  intro hind
  have h := (IndepFun_iff_Indep Y X μ).mp hind.symm
  have eq (b : Bool) : (∫ ω in Y ⁻¹' {b}, X ω ∂μ) / μ.real (Y ⁻¹' {b}) = ∫ ω, X ω ∂μ := by
    have hs : MeasurableSet[MeasurableSpace.comap Y inferInstance] (Y ⁻¹' {b}) :=
      ⟨{b}, measurableSet_singleton b, rfl⟩
    have e := Indep.setIntegral_eq_mul (f := id) hy.comap_le h hx.aemeasurable hs
      (aestronglyMeasurable_id (μ := μ.map X))
    simpa [id_eq, mul_div_cancel_left₀ _ (hpos b).ne'] using
      congrArg (fun z : ℝ => z / μ.real (Y ⁻¹' {b})) e
  exact hmean ((eq true).trans (eq false).symm)

end MathlibExt.Probability.RecursiveIndependence
