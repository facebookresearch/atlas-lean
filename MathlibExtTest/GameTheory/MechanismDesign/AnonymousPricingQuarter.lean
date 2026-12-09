/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingQuarter
import MathlibExtTest.GameTheory.MechanismDesign.ThresholdChordPricing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Tests for the factor-four bound on the seller's expected receipts from a common price. -/

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExtTest.GameTheory.MechanismDesign.ThresholdChordPricing

namespace MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingQuarter

/-! ### Expected revenue under the product law, and given raw curves -/

/-- The integral form on the heterogeneous instance: expected receipt at the irrational
threshold under `Measure.pi hetero` is at least `E / 4`. -/
theorem hetero_integral :
    (Real.sqrt 2 / 2 + 1 / 4) / 4 ≤
      ∫ v, anonymousReceipt ((Real.sqrt 2 / 2 + 1 / 4) / 2) v ∂Measure.pi hetero := by
  have h := quarter_exAnteObjective_le_expectedAnonymousRevenue hetero hetero_Iio_zero
    hetero_isRegular (q := ![1 / 2, 1 / 2]) (fun i => by fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_two]; norm_num)
  rw [exAnteObjective_hetero] at h
  exact h (by positivity)

/-- Two uniform bidders: the expected receipt of price `1/4` is exactly `15/64`. -/
example : ∫ v, anonymousReceipt (1 / 4 : ℝ) v ∂Measure.pi (fun _ : Fin 2 => unif) = 15 / 64 := by
  rw [expectedAnonymousRevenue_eq, real_Iio_eq_one_sub_acceptProb,
    acceptProb_unif_of_mem (by norm_num) (by norm_num)]
  norm_num

/-- A given curve realized by the uniform law: `R q = q * (1 - q)` is concave on `[0, 1]`,
vanishes at `0`, and price `1 - q` sells with probability exactly `q`, higher prices less. -/
theorem unif_rawCurve {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    ∃ v, acceptProb unif v = q ∧ (∀ w, v < w → acceptProb unif w < q) ∧
      q * (1 - q) = v * q := by
  refine ⟨1 - q, ?_, fun w hw => ?_, by ring⟩
  · rw [acceptProb_unif_of_mem (by linarith [hq.2]) (by linarith [hq.1])]
    ring
  · rcases le_or_gt w 1 with hw1 | hw1
    · rw [acceptProb_unif_of_mem (by linarith [hq.2]) hw1]
      linarith
    · rw [acceptProb_unif_of_one_lt hw1]
      exact hq.1

theorem concaveOn_unifCurve : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun q => q * (1 - q)) := by
  refine ⟨convex_Icc 0 1, fun x _ y _ s t hs ht hst => ?_⟩
  simp only [smul_eq_mul]
  have ht' : t = 1 - s := by linarith
  subst ht'
  nlinarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (x - y))]

/-- The supremum form applied to given curves: for two uniform bidders the ex ante
relaxation written with `R q = q * (1 - q)` is at most four times any bound on expected
anonymous-pricing revenue. -/
theorem unif_sSup_exAnte_le (A : ℝ)
    (hA : ∀ p, 0 ≤ p → ∫ v, anonymousReceipt p v ∂Measure.pi (fun _ : Fin 2 => unif) ≤ A) :
    sSup ((fun q => ∑ i, (fun _ : Fin 2 => fun x : ℝ => x * (1 - x)) i (q i)) ''
      {q : Fin 2 → ℝ | (∀ i, 0 ≤ q i) ∧ ∑ i, q i ≤ 1}) ≤ 4 * A :=
  sSup_exAnte_le_four_mul_of_expectedAnonymousRevenue_le (fun _ : Fin 2 => unif)
    (fun _ => unif_Iio_zero) (fun _ => concaveOn_unifCurve) (fun _ => by simp)
    (fun _ _ hq => unif_rawCurve hq) hA

/-- For one uniform bidder the receipt at price `p ∈ [0, 1]` is `p * (1 - p)`, at most `1/4`.
Above `1` no sale occurs. Apply the vector bound with this concrete price-uniform cap. -/
example : exAnteObjective (fun _ : Fin 1 => unif) (fun _ => 1 / 2) ≤ 4 * (1 / 4) := by
  apply exAnteObjective_le_four_mul_of_expectedAnonymousRevenue_le (fun _ : Fin 1 => unif)
    (fun _ => unif_Iio_zero) (fun _ => isRegular_unif) (fun _ => by norm_num) (by norm_num)
  intro p hp
  rw [expectedAnonymousRevenue_eq]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
    real_Iio_eq_one_sub_acceptProb]
  rcases le_or_gt p 1 with hp1 | hp1
  · rw [acceptProb_unif_of_mem hp hp1]
    nlinarith [sq_nonneg (p - 1 / 2)]
  · norm_num [acceptProb_unif_of_one_lt hp1]

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.revenueCurve_eq_of_acceptProb_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms revenueCurve_eq_of_acceptProb_eq

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.sSup_exAnte_le_four_mul_of_rawCurve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sSup_exAnte_le_four_mul_of_rawCurve

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.quarter_exAnteObjective_le_expectedAnonymousRevenue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quarter_exAnteObjective_le_expectedAnonymousRevenue

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.exAnteObjective_le_four_mul_of_expectedAnonymousRevenue_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exAnteObjective_le_four_mul_of_expectedAnonymousRevenue_le

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.sSup_exAnte_le_four_mul_of_expectedAnonymousRevenue_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sSup_exAnte_le_four_mul_of_expectedAnonymousRevenue_le

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingQuarter.0.MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingQuarter.hetero_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hetero_integral

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingQuarter.0.MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingQuarter.unif_sSup_exAnte_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unif_sSup_exAnte_le

end MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingQuarter
