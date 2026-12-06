/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import MathlibExt.GameTheory.MechanismDesign.FiniteSupportMenuRevenue
import MathlibExt.GameTheory.MechanismDesign.FiniteIndependentGoodsRevenue
import MathlibExt.GameTheory.MechanismDesign.TwoGoodPrices
import Mathlib.Tactic.NormNum

/-! # Auction labs: dependence, approximation and finite-support compression (weeks 9, 10, 13) -/

namespace AuctionCourse.Approximation

open MathlibExt.GameTheory.MechanismDesign
open MeasureTheory
open scoped ENNReal NNReal
noncomputable section

section MenuSize

open MenuSizeRevenue

/-- 9A. An offered entry's contribution is bounded by a grand-bundle post at its own price. -/
theorem w09_calculation (M : Menu (Fin 2)) (μ : Measure (Valuation (Fin 2))) (e : Offer (Fin 2)) :
    ((e.price : ℝ≥0∞) * μ {v | M.select v = some e}) ≤ MenuSizeRevenue.postedRevenue μ e.price := by
  unfold MenuSizeRevenue.postedRevenue
  apply mul_le_mul_right (measure_mono ?_) _
  intro v hv
  have hc := M.isChoice v
  rw [show M.select v = some e from hv] at hc
  exact price_le_bundleValue_of_isChoice hc

/-- 9B. Derive the menu-size bound in units of the best one-entry revenue. -/
theorem w09_derivation {I : Type*} [Fintype I] (μ : Measure (Valuation I)) (m : ℕ) :
    menuRevenue μ m ≤ (m : ℝ≥0∞) * menuRevenue μ 1 := by
  rw [menuRevenue_one]
  exact menuRevenue_le μ m

/-- 9C. At H=3, two entries earn 3/2 while the best bundle post earns 1. -/
theorem w09_counterexample :
    bundleRevenue (twoAxisLaw 3) = 1 ∧
      menuRevenue (twoAxisLaw 3) 2 = ((3 / 2 : ℝ≥0) : ℝ≥0∞) := by
  refine ⟨bundleRevenue_twoAxisLaw _ (by norm_num), ?_⟩
  rw [menuRevenue_twoAxisLaw 3 (by norm_num)]
  have h : (2 * 3 / (3 + 1) : ℝ≥0) = 3 / 2 := by norm_num
  exact congrArg (fun z : ℝ≥0 ↦ (z : ℝ≥0∞)) h

end MenuSize

section Product

open TwoGoodPrices

private def xMass (x : Bool) : ℝ := if x then 1 / 2 else 1 / 2
private def yMass (y : Bool) : ℝ := if y then 3 / 4 else 1 / 4
private def binaryValue (x : Bool) : ℝ := if x then 2 else 1

private def productMass (x y : Bool) : ℝ := xMass x * yMass y

/-- 10A. Nonidentical binary marginals have a diagonal atom, a separate optimum,
and a bundle price that strictly beats that optimum. -/
theorem w10_calculation : xMass true * yMass true = 3 / 8 ∧
    IsGreatest (separateRevenues productMass binaryValue binaryValue) (5 / 2) ∧
    bundled productMass binaryValue binaryValue 3 = 21 / 8 := by
  refine ⟨by norm_num [xMass, yMass], ⟨?_, ?_⟩, ?_⟩
  · exact ⟨2, 2, by norm_num, by norm_num, by
      norm_num [separate, Fintype.sum_bool, productMass, xMass, yMass, binaryValue,
        FiniteMonopolyRevenue.postedPayment]⟩
  · rintro r ⟨p, q, _, _, rfl⟩
    norm_num [separate_eq_marginal_sum, Fintype.sum_bool, productMass, xMass, yMass, binaryValue]
    unfold FiniteMonopolyRevenue.postedPayment
    split_ifs <;> linarith
  · norm_num [bundled, Fintype.sum_bool, productMass, xMass, yMass, binaryValue,
      FiniteMonopolyRevenue.postedPayment]

/-- 10B. Both signed-revenue bounds have product laws; only one uses a finite report domain. -/
theorem w10_derivation (μ ν : Measure ℝ≥0) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (s t : Finset ℝ≥0) (a : Measure ↥s) (b : Measure ↥t) [IsProbabilityMeasure a]
    [IsProbabilityMeasure b] :
    (⨆ M : MeasurableSellingMechanism twoGoodValue, M.expectedRevenue (μ.prod ν)) ≤
        ((2 * separateRevenue μ ν : ℝ≥0∞) : EReal) ∧
      (⨆ M : MeasurableSellingMechanism (fun z : ↥s × ↥t ↦ twoGoodValue (z.1, z.2)),
        M.expectedRevenue (a.prod b)) ≤
        ((2 * separateRevenue (a.map Subtype.val) (b.map Subtype.val) : ℝ≥0∞) : EReal) :=
  ⟨iSup_expectedRevenue_prod_le_two_separateRevenue μ ν,
    finite_iSup_expectedRevenue_prod_le_two_separateRevenue s t a b⟩

private def diagonal (x y : Bool) : ℝ := if x = y then 1 / 2 else 0

/-- 10C. A joint atom need not factor; even under independence, a raw slice may subsidize. -/
theorem w10_counterexample :
    diagonal true true / (∑ x, diagonal x true) = 1 ∧ (∑ y, diagonal true y) = 1 / 2 ∧
      (firstGoodSlice (separatePrices 1 1) 2).payment 0 = -1 := by
  norm_num [diagonal, Fintype.sum_bool, firstGoodSlice, separatePrices, postedPrice]

end Product

section Frontier

open MenuSizeRevenue Finset

/-- 13A. A budget of one non-outside offer gives exactly the bundle-price supremum. -/
theorem w13_calculation {I : Type*} [Fintype I] (μ : Measure (Valuation I)) :
    menuRevenue μ 1 = bundleRevenue μ := menuRevenue_one μ

/-- 13B. On a finite support, measurable signed OPT with no range restriction equals
the supremum for the corresponding finite menu budget. -/
theorem w13_derivation (μ : Measure (Valuation (Fin 2))) (s : Finset (Valuation (Fin 2)))
    (h : ∀ᵐ v ∂μ, v ∈ s) :
    (⨆ M : MeasurableSellingMechanism (additiveValue (ι := Fin 2)), M.expectedRevenue μ) =
      (menuRevenue μ s.card : EReal) :=
  iSup_expectedRevenue_eq_menuRevenue_of_ae_mem μ s h

/-- 13C. A unit price for each item has all 2^n bundles as outcomes on binary values. -/
theorem w13_counterexample (n : ℕ) :
    (∀ S : Finset (Fin n), (univ.filter fun i ↦ (1 : ℝ) ≤ (if i ∈ S then 2 else 0)) = S) ∧
      ((univ : Finset (Fin n)).powerset.erase ∅).card = 2 ^ n - 1 := by
  classical
  constructor
  · intro S
    ext i
    by_cases h : i ∈ S <;> norm_num [h]
  · rw [card_erase_of_mem (empty_mem_powerset _), card_powerset, card_univ, Fintype.card_fin]

end Frontier

#print axioms w09_calculation
#print axioms w09_derivation
#print axioms w09_counterexample
#print axioms w10_calculation
#print axioms w10_derivation
#print axioms w10_counterexample
#print axioms w13_calculation
#print axioms w13_derivation
#print axioms w13_counterexample

end
end AuctionCourse.Approximation
