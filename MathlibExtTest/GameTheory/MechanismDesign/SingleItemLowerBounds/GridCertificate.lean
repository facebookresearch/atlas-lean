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

-- ...and fails for the smaller bound `49 / 100`: it is not vacuous.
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
-- `r / (v + r) = 1 / 3`: for `0 ≤ t < v` the CDF is `t / (t + r)`, from the top on `1`.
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

-- Below zero the CDF is `0`, not the formula `t / (t + r)`, which would give `-1` at `-1/2`.
example : (triLaw θ).real (Iic (-1 / 2)) = 0 := by
  rw [measureReal_def, measure_mono_null (Iic_subset_Iio.2 (by norm_num : (-1 / 2 : ℝ) < 0))
    (triLaw_Iio_zero θ), ENNReal.toReal_zero]

/-! ## Two cells: the accumulated second-highest tail decides the check

Two independent bidders, each worth `2` with probability `1/4` and `0` otherwise, on the grid
`{0, 1}` (`den = 1`, `K = 2`). The closed CDFs at `0` and `1` are `3/4`, the strict ones `0` and
`3/4`, so `gridD = (1, 7/16)` and `gridC = (1/16, 1/16)`. The cells are
`2 · 7/16 = 7/8` and `1 · 1 + 1/16 = 17/16`: the bound `17/16` passes and `1` fails, and only the
tail term `1/16` of the second cell makes `1` fail. -/

private noncomputable def quarterTwo : Measure ℝ :=
  (3 / 4 : ENNReal) • Measure.dirac (0 : ℝ) + (1 / 4 : ENNReal) • Measure.dirac (2 : ℝ)

private theorem three_quarters_add_quarter : (3 / 4 : ENNReal) + 1 / 4 = 1 := by
  rw [ENNReal.div_add_div_same, show (3 : ENNReal) + 1 = 4 by norm_num,
    ENNReal.div_self (by norm_num) (by norm_num)]

private instance : IsProbabilityMeasure quarterTwo := ⟨by
  simp only [quarterTwo, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact three_quarters_add_quarter⟩

/-- Rational CDFs of `quarterTwo` at a point. -/
private def quarterCdf (strict : Bool) (t : ℚ) : Fin 2 → ℚ := fun _ =>
  if (if strict then 2 < t else 2 ≤ t) then 1 else if (if strict then 0 < t else 0 ≤ t) then 3 / 4
    else 0

example : gridD (fun k => quarterCdf true ((k : ℚ) / 1)) 1 = 7 / 16 ∧
    gridC (fun m => quarterCdf false ((m : ℚ) / 1)) 1 = 1 / 16 := by decide +kernel

example : gridCheck 1 2 (17 / 16) (fun m => quarterCdf false ((m : ℚ) / 1))
    (fun k => quarterCdf true ((k : ℚ) / 1)) = true := by decide +kernel

example : gridCheck 1 2 1 (fun m => quarterCdf false ((m : ℚ) / 1))
    (fun k => quarterCdf true ((k : ℚ) / 1)) = false := by decide +kernel

-- Sensitivity: with the tail bounds replaced by `0`, the bound `1` would pass.
example : gridLoop 1 1 (fun _ => 0) (gridD fun k => quarterCdf true ((k : ℚ) / 1)) 2 0 = true := by
  decide +kernel

private theorem quarterTwo_Iic (t : ℝ) :
    quarterTwo.real (Iic t) = if 2 ≤ t then 1 else if 0 ≤ t then 3 / 4 else 0 := by
  simp only [quarterTwo, measureReal_def, add_apply, smul_apply,
    Measure.dirac_apply' _ measurableSet_Iic, smul_eq_mul]
  by_cases h2 : 2 ≤ t
  · have h0 : (0 : ℝ) ≤ t := by linarith
    simp [Set.indicator, h2, h0]
    rw [← one_div, three_quarters_add_quarter, ENNReal.toReal_one]
  · by_cases h0 : 0 ≤ t
    · simp [Set.indicator, h2, h0, ENNReal.toReal_div]
    · simp [Set.indicator, h2, h0]

private theorem quarterTwo_Iio (t : ℝ) :
    quarterTwo.real (Iio t) = if 2 < t then 1 else if 0 < t then 3 / 4 else 0 := by
  simp only [quarterTwo, measureReal_def, add_apply, smul_apply,
    Measure.dirac_apply' _ measurableSet_Iio, smul_eq_mul]
  by_cases h2 : 2 < t
  · have h0 : (0 : ℝ) < t := by linarith
    simp [Set.indicator, h2, h0]
    rw [← one_div, three_quarters_add_quarter, ENNReal.toReal_one]
  · by_cases h0 : 0 < t
    · simp [Set.indicator, h2, h0, ENNReal.toReal_div]
    · simp [Set.indicator, h2, h0]

-- Soundness on the actual product law: every reserve `0 ≤ r ≤ 2` earns at most `17/16`.
example {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 2) :
    ∫ b, reserveReceipt r b ∂Measure.pi (fun _ : Fin 2 => quarterTwo) ≤ 17 / 16 := by
  have hle : ∀ᵐ x ∂quarterTwo, x ∈ Iic (2 : ℝ) := by
    rw [ae_iff]
    have : {x : ℝ | x ∉ Iic 2} = Ioi 2 := by ext; simp
    rw [this, ← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, ← ENNReal.ofReal_toReal
      (measure_ne_top _ _), ← measureReal_def, quarterTwo_Iic]
    norm_num
  have htop : ∀ᵐ b ∂Measure.pi (fun _ : Fin 2 => quarterTwo),
      secondHighestBid b ≤ ((2 : ℕ) : ℝ) / (1 : ℕ) := by
    filter_upwards [ae_forall_mem_of_ae (fun _ : Fin 2 => quarterTwo) (fun _ => hle)] with b hb
    refine secondHighestBid_le_of_forall_ne (by norm_num) 0 fun j _ => ?_
    simpa using hb j
  have hcast : ∀ m : ℕ, ((m : ℝ) / (1 : ℕ)) = (((m : ℚ) / 1 : ℚ) : ℝ) := fun m => by
    push_cast; rfl
  have := reserveRevenue_le_of_gridCheck (fun _ : Fin 2 => quarterTwo) (den := 1) (K := 2)
    (by norm_num) (by norm_num) (A := 17 / 16) (g := fun m => quarterCdf false ((m : ℚ) / 1))
    (l := fun k => quarterCdf true ((k : ℚ) / 1))
    (fun m hm i => by rw [hcast, quarterTwo_Iic]; interval_cases m <;> norm_num [quarterCdf])
    (fun k hk i => by rw [hcast, quarterTwo_Iio]; interval_cases k <;> norm_num [quarterCdf])
    htop (by decide +kernel) (r := r) hr0 (by push_cast; linarith)
  rwa [show ((17 / 16 : ℚ) : ℝ) = 17 / 16 by norm_num] at this

/-! ## Marginal CDFs are not enough: product versus correlated laws

Two bidders whose values are each `0` or `2` with probability `1/2`. Under the product law the
second-highest value exceeds `1` with probability `1/4`, the value of `secondTail` at the closed
CDFs `(1/2, 1/2)`. If both bidders have one common value, the marginals are the same but that
probability is at least `1/2`. If the profiles `(0, 2)` and `(2, 0)` are equally likely, the strict
CDFs at `1` are again `1/2`, so `1 - ∏ l = 3/4`, yet some value reaches `1` surely. -/

private noncomputable def fair : Measure ℝ :=
  (1 / 2 : ENNReal) • Measure.dirac (0 : ℝ) + (1 / 2 : ENNReal) • Measure.dirac (2 : ℝ)

private instance : IsProbabilityMeasure fair := ⟨by
  simp only [fair, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1⟩

example : secondTail (fun _ : Fin 2 => (1 / 2 : ℚ)) = 1 / 4 ∧
    1 - ∏ _i : Fin 2, (1 / 2 : ℚ) = 3 / 4 := by decide +kernel

private theorem fair_Iic_one : fair (Iic 1) = 1 / 2 := by
  simp [fair, add_apply, smul_apply, Measure.dirac_apply' _ measurableSet_Iic,
    Set.indicator]

-- The product law: the probability is exactly `1/4`.
example : Measure.pi (fun _ : Fin 2 => fair) {b | 1 < secondHighestBid b} =
    ENNReal.ofReal (1 / 4) := by
  rw [MathlibExt.Probability.OrderStatistics.pi_lt_secondHighestBid_eq _ zero_le_one]
  simp only [fair_Iic_one, Fin.prod_univ_two, Fin.sum_univ_two]
  congr 1
  simp
  norm_num

/-- Comonotone: one common value `0` or `2`. -/
private noncomputable def comono : Measure (Fin 2 → ℝ) :=
  (1 / 2 : ENNReal) • Measure.dirac ![0, 0] + (1 / 2 : ENNReal) • Measure.dirac ![2, 2]

example (i : Fin 2) : (comono.map fun b => b i) = fair := by
  have hm : Measurable fun b : Fin 2 → ℝ => b i := measurable_pi_apply i
  simp only [comono, fair, Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_dirac' hm]
  fin_cases i <;> simp

example : (1 / 2 : ENNReal) ≤ comono {b | 1 < secondHighestBid b} := by
  have hmem : ![(2 : ℝ), 2] ∈ {b : Fin 2 → ℝ | 1 < secondHighestBid b} := by
    rw [Set.mem_ofPred_eq, lt_secondHighestBid_iff zero_le_one]
    exact ⟨0, 1, by decide, by norm_num, by norm_num⟩
  simp only [comono, add_apply, smul_apply, smul_eq_mul]
  rw [Measure.dirac_apply_of_mem hmem, mul_one]
  exact le_add_self

/-- Countermonotone: the profiles `(0, 2)` and `(2, 0)`, equally likely. -/
private noncomputable def counter : Measure (Fin 2 → ℝ) :=
  (1 / 2 : ENNReal) • Measure.dirac ![0, 2] + (1 / 2 : ENNReal) • Measure.dirac ![2, 0]

example (i : Fin 2) : (counter.map fun b => b i) = fair := by
  have hm : Measurable fun b : Fin 2 → ℝ => b i := measurable_pi_apply i
  simp only [counter, fair, Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_dirac' hm]
  fin_cases i
  · simp
  · simp [add_comm]

example : counter {b | ∃ i, (1 : ℝ) ≤ b i} = 1 := by
  have h1 : ![(0 : ℝ), 2] ∈ {b : Fin 2 → ℝ | ∃ i, (1 : ℝ) ≤ b i} := ⟨1, by norm_num⟩
  have h2 : ![(2 : ℝ), 0] ∈ {b : Fin 2 → ℝ | ∃ i, (1 : ℝ) ≤ b i} := ⟨0, by norm_num⟩
  simp only [counter, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem h1, Measure.dirac_apply_of_mem h2, mul_one]
  exact ENNReal.add_halves 1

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
