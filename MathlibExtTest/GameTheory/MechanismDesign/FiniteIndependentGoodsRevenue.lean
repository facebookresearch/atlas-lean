/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.FiniteIndependentGoodsRevenue
public import MathlibExtTest.GameTheory.MechanismDesign.ScalarSellingRevenue
public import Mathlib.Tactic.NormNum

/-!
# Tests for the finite-support Hart–Nisan inequality

Mechanisms on the product of the two finite supports `{1, 2}`, with IC and IR imposed only on
those four reports, under the nonidentical laws of the scalar tests.
-/

open MeasureTheory Set
open scoped ENNReal NNReal
open MathlibExt.GameTheory.MechanismDesign
open MathlibExtTest.GameTheory.MechanismDesign.ScalarSellingRevenue

private noncomputable def support : Finset ℝ≥0 := {1, 2}
private noncomputable def low : ↥support := ⟨1, by simp [support]⟩
private noncomputable def high : ↥support := ⟨2, by simp [support]⟩
private noncomputable def finiteX : Measure ↥support := twoPoint low high (1 / 2) (1 / 2)
private noncomputable def finiteY : Measure ↥support := twoPoint low high (1 / 4) (3 / 4)
private instance : IsProbabilityMeasure finiteX := twoPoint_probability _ _ (by norm_num)
private instance : IsProbabilityMeasure finiteY := twoPoint_probability _ _ (by norm_num)

private lemma finite_laws :
    finiteX.map Subtype.val = lawX ∧ finiteY.map Subtype.val = lawY := by
  classical
  constructor <;> apply Measure.ext <;> intro s hs
  · rw [Measure.map_apply measurable_subtype_coe hs, finiteX, lawX, twoPoint_apply _ _ _ _ hs,
      twoPoint_apply _ _ _ _ (measurable_subtype_coe hs)]
    simp only [mem_preimage, low, high]
  · rw [Measure.map_apply measurable_subtype_coe hs, finiteY, lawY, twoPoint_apply _ _ _ _ hs,
      twoPoint_apply _ _ _ _ (measurable_subtype_coe hs)]
    simp only [mem_preimage, low, high]

/-- The same mechanism bound with only the four supported reports admissible. -/
example :
    (⨆ M : MeasurableSellingMechanism (fun z : ↥support × ↥support => twoGoodValue (z.1, z.2)),
      M.expectedRevenue (finiteX.prod finiteY)) ≤ 5 := by
  have h := finite_iSup_expectedRevenue_prod_le_two_separateRevenue support support finiteX finiteY
  rw [finite_laws.1, finite_laws.2, separateRevenue_eq_add, lawX_monopoly, lawY_monopoly] at h
  have h₅ : 2 * (1 + ((3 / 2 : ℝ≥0) : ℝ≥0∞)) = 5 := by
    exact_mod_cast (show (2 : ℝ≥0) * (1 + 3 / 2) = 5 by norm_num)
  rw [h₅] at h
  exact h

/-- A bundle price of `3` defined only on the four supported reports. -/
private noncomputable def supportBundle :
    MeasurableSellingMechanism (fun z : ↥support × ↥support => twoGoodValue (z.1, z.2)) where
  alloc z := ((postedPrice 3).alloc (z.1.1 + z.2.1), (postedPrice 3).alloc (z.1.1 + z.2.1))
  payment z := (postedPrice 3).payment (z.1.1 + z.2.1)
  measurable_alloc := measurable_of_finite _
  measurable_payment := measurable_of_finite _
  dsic x r := by
    simpa only [scalarValue, twoGoodValue, NNReal.coe_add, add_mul] using
      (postedPrice 3).dsic (x.1.1 + x.2.1) (r.1.1 + r.2.1)
  ir x := by
    simpa only [scalarValue, twoGoodValue, NNReal.coe_add, add_mul] using
      (postedPrice 3).ir (x.1.1 + x.2.1)

private lemma supportBundle_revenue :
    supportBundle.positiveRevenue (finiteX.prod finiteY) = ((21 / 8 : ℝ≥0) : ℝ≥0∞) := by
  let f := fun z => ENNReal.ofReal (supportBundle.payment z)
  have hf : Measurable f := supportBundle.measurable_payment.ennreal_ofReal
  change (∫⁻ z, f z ∂finiteX.prod finiteY) = _
  rw [lintegral_prod f hf.aemeasurable, finiteX, finiteY, lintegral_twoPoint, lintegral_twoPoint,
    lintegral_twoPoint]
  have h₁₁ : f (low, low) = 0 := by norm_num [f, supportBundle, postedPrice, low]
  have h₁₂ : f (low, high) = ((3 : ℝ≥0) : ℝ≥0∞) := by
    norm_num [f, supportBundle, postedPrice, low, high]
  have h₂₁ : f (high, low) = ((3 : ℝ≥0) : ℝ≥0∞) := by
    norm_num [f, supportBundle, postedPrice, low, high]
  have h₂₂ : f (high, high) = ((3 : ℝ≥0) : ℝ≥0∞) := by
    norm_num [f, supportBundle, postedPrice, high]
  rw [h₁₁, h₁₂, h₂₁, h₂₂]
  exact_mod_cast (show (1 / 2 : ℝ≥0) * ((1 / 4) * 0 + (3 / 4) * 3) +
    (1 / 2) * ((1 / 4) * 3 + (3 / 4) * 3) = 21 / 8 by norm_num)

/-- The support-only optimum lies between the bundle's `21/8` and the bound `5`, so the bound
is not vacuous and separate selling (`5/2`) is not optimal on the supports either. -/
example :
    ((21 / 8 : ℝ≥0) : ℝ≥0∞) ≤ MeasurableSellingMechanism.optimalRevenue
        (fun z : ↥support × ↥support => twoGoodValue (z.1, z.2)) (finiteX.prod finiteY) ∧
      MeasurableSellingMechanism.optimalRevenue
        (fun z : ↥support × ↥support => twoGoodValue (z.1, z.2)) (finiteX.prod finiteY) ≤ 5 := by
  refine ⟨supportBundle_revenue ▸ le_iSup (fun M : MeasurableSellingMechanism
    (fun z : ↥support × ↥support => twoGoodValue (z.1, z.2)) =>
      M.positiveRevenue (finiteX.prod finiteY)) supportBundle, ?_⟩
  have h := finite_optimalRevenue_prod_le_two_separateRevenue support support finiteX finiteY
  rw [finite_laws.1, finite_laws.2, separateRevenue_eq_add, lawX_monopoly, lawY_monopoly] at h
  have h₅ : 2 * (1 + ((3 / 2 : ℝ≥0) : ℝ≥0∞)) = 5 := by
    exact_mod_cast (show (2 : ℝ≥0) * (1 + 3 / 2) = 5 by norm_num)
  rwa [h₅] at h
