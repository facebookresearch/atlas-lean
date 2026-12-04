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

/-! # Tests for the two-independent-good Hart–Nisan inequality -/

open MeasureTheory Set
open scoped ENNReal NNReal
open MathlibExt.GameTheory.MechanismDesign
open MathlibExtTest.GameTheory.MechanismDesign.ScalarSellingRevenue

/-- Theorem 1 in terms of the one-good optima: for these nonidentical independent priors the
full-domain optimum is at most `2 · (1 + 3/2) = 5`. -/
example : MeasurableSellingMechanism.optimalRevenue twoGoodValue (lawX.prod lawY) ≤ 5 := by
  have h := optimalRevenue_prod_le_two_mul_add_optimalRevenue lawX lawY
  rw [scalar_optimalRevenue_eq_monopolyRevenue, scalar_optimalRevenue_eq_monopolyRevenue,
    lawX_monopoly, lawY_monopoly] at h
  convert h using 1
  norm_cast
  norm_num

/-- Nonidentical independent priors: the checked full-domain optimum is at most 5. -/
example : MeasurableSellingMechanism.optimalRevenue twoGoodValue (lawX.prod lawY) ≤ 5 := by
  have h := optimalRevenue_prod_le lawX lawY
  rw [lawX_monopoly, lawY_monopoly] at h
  convert h using 1
  norm_cast
  norm_num

/-- The `(2, 2)` diagonal atom of this product has mass `3/8`; it lies in both closed regions
of the proof. -/
example : lawX.prod lawY ({2} ×ˢ {2}) = ((3 / 8 : ℝ≥0) : ℝ≥0∞) := by
  rw [Measure.prod_prod, lawX, lawY, twoPoint_apply _ _ _ _ (measurableSet_singleton _),
    twoPoint_apply _ _ _ _ (measurableSet_singleton _)]
  have h12 : (1 : ℝ≥0) ≠ 2 := by norm_num
  simp only [mem_singleton_iff, h12, ite_false, ite_true, zero_add]
  exact_mod_cast (show (1 / 2 : ℝ≥0) * (3 / 4) = 3 / 8 by norm_num)

private noncomputable def bundlePrice (t : ℝ≥0) : MeasurableSellingMechanism twoGoodValue where
  alloc z := ((postedPrice t).alloc (z.1 + z.2), (postedPrice t).alloc (z.1 + z.2))
  payment z := (postedPrice t).payment (z.1 + z.2)
  measurable_alloc :=
    let h := (postedPrice t).measurable_alloc.comp (measurable_fst.add measurable_snd)
    h.prodMk h
  measurable_payment := (postedPrice t).measurable_payment.comp (measurable_fst.add measurable_snd)
  dsic x r := by
    simpa only [scalarValue, twoGoodValue, NNReal.coe_add, add_mul] using
      (postedPrice t).dsic (x.1 + x.2) (r.1 + r.2)
  ir x := by
    simpa only [scalarValue, twoGoodValue, NNReal.coe_add, add_mul] using
      (postedPrice t).ir (x.1 + x.2)

private lemma bundlePrice_revenue :
    (bundlePrice 3).positiveRevenue (lawX.prod lawY) = ((21 / 8 : ℝ≥0) : ℝ≥0∞) := by
  let f := fun z => ENNReal.ofReal ((bundlePrice 3).payment z)
  have hf : Measurable f := (bundlePrice 3).measurable_payment.ennreal_ofReal
  change (∫⁻ z, f z ∂lawX.prod lawY) = _
  rw [lintegral_prod f hf.aemeasurable, lawX, lawY, lintegral_twoPoint, lintegral_twoPoint,
    lintegral_twoPoint]
  have h₁₁ : f (1, 1) = 0 := by norm_num [f, bundlePrice, postedPrice]
  have h₁₂ : f (1, 2) = ((3 : ℝ≥0) : ℝ≥0∞) := by norm_num [f, bundlePrice, postedPrice]
  have h₂₁ : f (2, 1) = ((3 : ℝ≥0) : ℝ≥0∞) := by norm_num [f, bundlePrice, postedPrice]
  have h₂₂ : f (2, 2) = ((3 : ℝ≥0) : ℝ≥0∞) := by norm_num [f, bundlePrice, postedPrice]
  rw [h₁₁, h₁₂, h₂₁, h₂₂]
  exact_mod_cast (show (1 / 2 : ℝ≥0) * ((1 / 4) * 0 + (3 / 4) * 3) +
    (1 / 2) * ((1 / 4) * 3 + (3 / 4) * 3) = 21 / 8 by norm_num)

/-- Counterexample to equality: a bundle at 3 beats the optimal separate prices. -/
example : separateRevenue lawX lawY <
    MeasurableSellingMechanism.optimalRevenue twoGoodValue (lawX.prod lawY) := by
  rw [separateRevenue_eq_add, lawX_monopoly, lawY_monopoly]
  have h : (1 : ℝ) + 3 / 2 < 21 / 8 := by norm_num
  have h' : (1 : ℝ≥0) + 3 / 2 < 21 / 8 := by exact_mod_cast h
  refine lt_of_lt_of_le (show 1 + ((3 / 2 : ℝ≥0) : ℝ≥0∞) < ((21 / 8 : ℝ≥0) : ℝ≥0∞) by
    exact_mod_cast h') ?_
  rw [← bundlePrice_revenue]
  exact le_iSup (fun M : MeasurableSellingMechanism twoGoodValue =>
    M.positiveRevenue (lawX.prod lawY)) (bundlePrice 3)

/-- A correlated diagonal law with the same fair marginal for each coordinate. -/
private noncomputable def diagonalLaw : Measure (ℝ≥0 × ℝ≥0) :=
  twoPoint (1, 1) (2, 2) (1 / 2) (1 / 2)

private lemma diagonal_marginals :
    diagonalLaw.map Prod.fst = lawX ∧ diagonalLaw.map Prod.snd = lawX := by
  classical
  constructor <;> apply Measure.ext <;> intro s hs
  · rw [Measure.map_apply measurable_fst hs, diagonalLaw, lawX, twoPoint_apply _ _ _ _ hs,
      twoPoint_apply _ _ _ _ (measurable_fst hs)]
    simp only [mem_preimage]
  · rw [Measure.map_apply measurable_snd hs, diagonalLaw, lawX, twoPoint_apply _ _ _ _ hs,
      twoPoint_apply _ _ _ _ (measurable_snd hs)]
    simp only [mem_preimage]

/-- The diagonal law with fair marginals is not their product: the entire `Y = 2` atom has
`X = 2`, though the marginal `X = 2` probability is only one half. So the joint expectation
cannot be rebuilt by averaging, against the marginal of `Y`, fixed-`y` integrals taken under
the marginal of `X` instead of the conditional law of `X` given `Y = y`. -/
example : diagonalLaw ({2} ×ˢ {2}) ≠
    (diagonalLaw.map Prod.fst) {2} * (diagonalLaw.map Prod.snd) {2} := by
  rw [diagonal_marginals.1, diagonal_marginals.2, diagonalLaw, lawX,
    twoPoint_apply _ _ _ _ ((measurableSet_singleton _).prod (measurableSet_singleton _)),
    twoPoint_apply _ _ _ _ (measurableSet_singleton _)]
  have h12 : (1 : ℝ≥0) ≠ 2 := by norm_num
  simp only [mem_prod, mem_singleton_iff, h12, and_self, ite_false, ite_true, zero_add]
  have h : (1 / 2 : ℝ) ≠ (1 / 2) * (1 / 2) := by norm_num
  exact_mod_cast (show (1 / 2 : ℝ≥0) ≠ (1 / 2) * (1 / 2) from
    fun he => h (congrArg Subtype.val he))

/-- The adjusted scalar payment can be negative even when the original rule never subsidizes. -/
example : (firstGoodSlice (separatePrices 1 1) 2).payment 0 = -1 := by
  norm_num [firstGoodSlice, separatePrices, postedPrice]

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
