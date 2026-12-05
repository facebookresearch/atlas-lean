/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.GridCertificate

namespace MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.GridCertificate

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-! ## Rounding -/

example : ceilQ (1 / 3) = 3333334 / 10000000 := by decide +kernel

example : (1 / 3 : ℚ) ≤ ceilQ (1 / 3) := le_ceilQ _

/-! ## A small instance: point masses at `1` and `1 / 2` -/

private noncomputable def halfOne : Fin 2 → Measure ℝ :=
  ![Measure.dirac ((1 : ℚ) : ℝ), Measure.dirac ((1 / 2 : ℚ) : ℝ)]

private instance (i : Fin 2) : IsProbabilityMeasure (halfOne i) := by
  fin_cases i <;> simp only [halfOne] <;> exact Measure.dirac.isProbabilityMeasure

/-- Rational CDFs at a point. -/
private def halfOneCdf (strict : Bool) (t : ℚ) : Fin 2 → ℚ :=
  ![if (if strict then 1 < t else 1 ≤ t) then 1 else 0,
    if (if strict then 1 / 2 < t else 1 / 2 ≤ t) then 1 else 0]

private theorem halfOne_cdf (strict : Bool) (t : ℚ) (i : Fin 2) :
    (halfOne i).real (if strict then Iio (t : ℝ) else Iic (t : ℝ)) =
      (halfOneCdf strict t i : ℝ) := by
  cases strict <;> fin_cases i <;> simp only [halfOne, halfOneCdf, Bool.false_eq_true, ite_false,
    ite_true]
  · exact dirac_real_Iic_cast _ _
  · exact dirac_real_Iic_cast _ _
  · exact dirac_real_Iio_cast _ _
  · exact dirac_real_Iio_cast _ _

-- The certificate on the grid `{0}` with step `1 / 2` passes for the true maximum `1 / 2`...
example : gridCheck 2 1 (1 / 2) (fun m => halfOneCdf false ((m : ℚ) / 2))
    (fun m => halfOneCdf true ((m : ℚ) / 2)) = true := by decide +kernel

-- ...and fails for any smaller bound: it is not vacuous.
example : gridCheck 2 1 (49 / 100) (fun m => halfOneCdf false ((m : ℚ) / 2))
    (fun m => halfOneCdf true ((m : ℚ) / 2)) = false := by decide +kernel

-- Soundness applied: every reserve `0 ≤ r ≤ 1 / 2` earns at most `1 / 2`.
example {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    ∫ b, reserveReceipt r b ∂Measure.pi halfOne ≤ 1 / 2 := by
  have htop : ∀ᵐ b ∂Measure.pi halfOne, secondHighestBid b ≤ ((1 : ℕ) : ℝ) / (2 : ℕ) := by
    have h := ae_forall_mem_of_ae halfOne (s := ![univ, Iic (1 / 2)]) (by
      intro i
      fin_cases i
      · exact Filter.Eventually.of_forall fun _ => mem_univ _
      · exact (ae_dirac_iff measurableSet_Iic).mpr (by norm_num))
    filter_upwards [h] with b hb
    refine secondHighestBid_le_of_forall_ne (by norm_num) 0 fun j hj => ?_
    have := hb j
    fin_cases j
    · exact absurd rfl hj
    · simpa using this
  have hcast : ∀ m : ℕ, ((m : ℝ) / (2 : ℕ)) = (((m : ℚ) / 2 : ℚ) : ℝ) := fun m => by push_cast; rfl
  have := reserveRevenue_le_of_gridCheck halfOne (den := 2) (K := 1) (by norm_num)
    (by norm_num) (A := 1 / 2) (g := fun m => halfOneCdf false ((m : ℚ) / 2))
    (l := fun m => halfOneCdf true ((m : ℚ) / 2))
    (fun m _ i => by rw [hcast]; exact halfOne_cdf false _ i)
    (fun k _ i => by rw [hcast]; exact halfOne_cdf true _ i) htop (by decide +kernel)
    (r := r) hr0 (by push_cast; linarith)
  rwa [show ((1 / 2 : ℚ) : ℝ) = 1 / 2 by norm_num] at this

/-! ## Outside the certified interval -/

private theorem pi_halfOne : Measure.pi halfOne = Measure.dirac ![1, 1 / 2] := by
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Fin.prod_univ_two]
  simp only [halfOne, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Measure.dirac_apply' _ (hs 0), Measure.dirac_apply' _ (hs 1)]
  by_cases h0 : ((1 : ℚ) : ℝ) ∈ s 0 <;> by_cases h1 : ((1 / 2 : ℚ) : ℝ) ∈ s 1 <;>
    simp_all [Set.indicator, Fin.forall_fin_two]

-- The reserve `1 > 1 / 2` lies outside `[0, K / den] = [0, 1 / 2]`. It sells to the bidder of
-- value `1` at price `1`, so it earns `1`, more than the certified bound `1 / 2`.
private theorem halfOne_receipt_one : ∫ b, reserveReceipt 1 b ∂Measure.pi halfOne = 1 := by
  rw [pi_halfOne, integral_dirac, reserveReceipt_finTwo]
  norm_num

-- Rejected: the certified bound does not extend to the reserve `1`.
example : ¬ (∫ b, reserveReceipt 1 b ∂Measure.pi halfOne ≤ 1 / 2) := by
  rw [halfOne_receipt_one]; norm_num

/-! ## Canonical triangular laws at a point -/

-- `triLaw θ` with top value `v = 2` and scale `r = 1`, so its atom at `2` has mass
-- `r / (v + r) = 1 / 3`: below the top the CDF is `t / (t + r)`, from the top on `1`.
private noncomputable def θ : TriParam := ⟨2, 1, by norm_num, by norm_num⟩

example : (triLaw θ).real (Iic 1) = 1 / 2 := by
  rw [triLaw_real_Iic_eq θ (by norm_num)]; norm_num [θ]

-- The top atom: strictly below `2` has mass `2 / 3`, up to `2` has mass `1`.
example : (triLaw θ).real (Iio 2) = 2 / 3 ∧ (triLaw θ).real (Iic 2) = 1 := by
  rw [triLaw_real_Iio_eq θ (by norm_num), triLaw_real_Iic_eq θ (by norm_num)]
  norm_num [θ]

-- So the top atom `{2}` sells with probability `1 / 3`.
example : (triLaw θ).real (Ici 2) = 1 / 3 := by
  rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio, triLaw_real_Iio_eq θ (by norm_num)]
  norm_num [θ]

/-! ## Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.reserveRevenue_le_of_gridCheck' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reserveRevenue_le_of_gridCheck

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.triLaw_real_Iic_cast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms triLaw_real_Iic_cast

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.ae_triLaw_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_triLaw_le

end MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.GridCertificate
