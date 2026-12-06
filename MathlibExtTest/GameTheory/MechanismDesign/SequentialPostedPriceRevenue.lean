/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SequentialPostedPriceRevenue


/-! # Tests for sequential posted-price revenue and the pricing benchmarks

* A strict gap: bidder `0` has value `1` and bidder `1` has value `0` or `2` with
  probability `1/2` each. Every common price earns at most `1`, and the price `1` earns `1`,
  so the anonymous pricing benchmark is `1`. Offering bidder `1` the price `2` first and then
  bidder `0` the price `1` earns `3/2`.
* The constant-price witness at that law, computed both by the anonymous formula and by the
  sequential product formula.
* An unbounded law, values `4 ^ k` with probability `2⁻¹ ^ (k + 1)`: both benchmarks are `⊤`.
-/

open Set MeasureTheory
open scoped ENNReal
open MathlibExt.GameTheory.MechanismDesign SingleItemPricing

/-- If the first bidder accepts at equality, a later bidder pays zero even if its offer is
negative. Thus its payment need not be bounded above by its own price. -/
example : (sequentialPostedPrice (Equiv.refl (Fin 2)) ![(1 : ℝ), -1]).pay ![1, 0] 1 = 0 := by
  apply sequentialPostedPrice_pay_of_not_isFirstAcceptor
  intro h
  have earlier := h.2 0 (by decide)
  norm_num at earlier

private noncomputable def twoPoint (a b : ℝ) : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac a + Measure.dirac b)

private instance (a b : ℝ) : IsProbabilityMeasure (twoPoint a b) := by
  constructor
  norm_num [twoPoint, add_apply, ENNReal.inv_two_add_inv_two]

private noncomputable def gapLaw : Fin 2 → Measure ℝ := ![Measure.dirac 1, twoPoint 0 2]

private instance (i : Fin 2) : IsProbabilityMeasure (gapLaw i) := by
  fin_cases i
  · change IsProbabilityMeasure (Measure.dirac (1 : ℝ))
    infer_instance
  · change IsProbabilityMeasure (twoPoint 0 2)
    infer_instance

private theorem dirac_real {a : ℝ} {s : Set ℝ} (hs : MeasurableSet s) [Decidable (a ∈ s)] :
    (Measure.dirac a).real s = if a ∈ s then 1 else 0 := by
  rw [measureReal_def, Measure.dirac_apply' _ hs]
  split_ifs with h <;> simp [h]

private theorem twoPoint_real {a b : ℝ} {s : Set ℝ} (hs : MeasurableSet s) [Decidable (a ∈ s)]
    [Decidable (b ∈ s)] :
    (twoPoint a b).real s = ((if a ∈ s then 1 else 0) + (if b ∈ s then 1 else 0)) / 2 := by
  rw [measureReal_def, twoPoint, smul_apply, add_apply,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;> norm_num [ha, hb, ENNReal.toReal_inv]

/-- The two-step schedule, bidder `1` at price `2` and then bidder `0` at price `1`, earns
`3/2`: `2 · Pr(v₁ ≥ 2) + 1 · Pr(v₀ ≥ 1) · Pr(v₁ < 2) = 1 + 1/2`. -/
example : sequentialPostedPriceRevenue gapLaw (Equiv.swap 0 1) ![1, 2] = 3 / 2 := by
  have h0 : Finset.univ.filter (fun j : Fin 2 => (Equiv.swap 0 1).symm j <
      (Equiv.swap 0 1).symm 0) = {1} := by decide
  have h1 : Finset.univ.filter (fun j : Fin 2 => (Equiv.swap 0 1).symm j <
      (Equiv.swap 0 1).symm 1) = ∅ := by decide
  rw [sequentialPostedPriceRevenue_eq, Fin.sum_univ_two, h0, h1, Finset.prod_singleton,
    Finset.prod_empty]
  simp only [gapLaw, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [dirac_real measurableSet_Ici, twoPoint_real measurableSet_Iio,
    twoPoint_real measurableSet_Ici]
  norm_num

/-- Expected anonymous receipt at the gap law: `p * (1 - Pr(v₀ < p) · Pr(v₁ < p))`. -/
private theorem gap_anonymous (p : ℝ) :
    ∫ v, anonymousReceipt p v ∂Measure.pi gapLaw =
      p * (1 - (if (1 : ℝ) < p then 1 else 0) *
        (((if (0 : ℝ) < p then 1 else 0) + (if (2 : ℝ) < p then 1 else 0)) / 2)) := by
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_two]
  simp only [gapLaw, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [dirac_real measurableSet_Iio, twoPoint_real measurableSet_Iio]
  simp only [mem_Iio]

/-- Every common price `p ≥ 0` earns at most `1` at the gap law, and `p = 1` earns `1`. -/
example : anonymousPricingBenchmark gapLaw = 1 := by
  refine le_antisymm ((anonymousPricingBenchmark_le_iff gapLaw).mpr fun p hp => ?_) ?_
  · rw [gap_anonymous, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    split_ifs with h1 h0 h2 h2 <;> nlinarith
  · have h := ofReal_integral_anonymousReceipt_le_benchmark gapLaw (p := 1) zero_le_one
    rw [gap_anonymous] at h
    norm_num at h
    exact h

/-- **Strict gap**: anonymous pricing earns strictly less than sequential posted prices at
the gap law. -/
example : anonymousPricingBenchmark gapLaw < sequentialPostedPriceBenchmark gapLaw := by
  have hap : anonymousPricingBenchmark gapLaw ≤ 1 :=
    (anonymousPricingBenchmark_le_iff gapLaw).mpr fun p hp => by
      rw [gap_anonymous, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      split_ifs with h1 h0 h2 h2 <;> nlinarith
  have hspm : ENNReal.ofReal (3 / 2) ≤ sequentialPostedPriceBenchmark gapLaw := by
    have hrev : sequentialPostedPriceRevenue gapLaw (Equiv.swap 0 1) ![1, 2] = 3 / 2 := by
      have h0 : Finset.univ.filter (fun j : Fin 2 => (Equiv.swap 0 1).symm j <
          (Equiv.swap 0 1).symm 0) = {1} := by decide
      have h1 : Finset.univ.filter (fun j : Fin 2 => (Equiv.swap 0 1).symm j <
          (Equiv.swap 0 1).symm 1) = ∅ := by decide
      rw [sequentialPostedPriceRevenue_eq, Fin.sum_univ_two, h0, h1, Finset.prod_singleton,
        Finset.prod_empty]
      simp only [gapLaw, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [dirac_real measurableSet_Ici, twoPoint_real measurableSet_Iio,
        twoPoint_real measurableSet_Ici]
      norm_num
    rw [← hrev]
    exact (ofReal_sequentialPostedPriceRevenue_le_benchmarkAt gapLaw (Equiv.swap 0 1)
      (fun i => by fin_cases i <;> norm_num)).trans
      (sequentialPostedPriceBenchmarkAt_le gapLaw _)
  calc anonymousPricingBenchmark gapLaw ≤ 1 := hap
    _ < ENNReal.ofReal (3 / 2) := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    _ ≤ _ := hspm

/-- **Constant-price witness, two derivations.** In every order the common price `2` earns
`1` at the gap law by the anonymous formula; in the identity order the sequential product
formula gives the same value, `2 · Pr(v₀ ≥ 2) + 2 · Pr(v₁ ≥ 2) · Pr(v₀ < 2) = 0 + 1`. -/
example (σ : Equiv.Perm (Fin 2)) :
    sequentialPostedPriceRevenue gapLaw σ (fun _ => 2) = 1 ∧
      sequentialPostedPriceRevenue gapLaw 1 (fun _ => 2) = 1 := by
  constructor
  · rw [sequentialPostedPriceRevenue_const, gap_anonymous]
    norm_num
  · have h0 : Finset.univ.filter (fun j : Fin 2 => (1 : Equiv.Perm (Fin 2)).symm j <
        (1 : Equiv.Perm (Fin 2)).symm 0) = ∅ := by decide
    have h1 : Finset.univ.filter (fun j : Fin 2 => (1 : Equiv.Perm (Fin 2)).symm j <
        (1 : Equiv.Perm (Fin 2)).symm 1) = {0} := by decide
    rw [sequentialPostedPriceRevenue_eq, Fin.sum_univ_two, h0, h1, Finset.prod_singleton,
      Finset.prod_empty]
    simp only [gapLaw, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [dirac_real measurableSet_Ici, twoPoint_real measurableSet_Ici,
      dirac_real measurableSet_Iio]
    norm_num

/-- The payments of every schedule are integrable at the gap law, and nonnegative prices earn
nonnegative revenue. -/
example (σ : Equiv.Perm (Fin 2)) (p : Fin 2 → ℝ) (hp : ∀ i, 0 ≤ p i) :
    Integrable (fun b => ∑ i, (sequentialPostedPrice σ p).pay b i) (Measure.pi gapLaw) ∧
      0 ≤ sequentialPostedPriceRevenue gapLaw σ p :=
  ⟨integrable_sum_pay_sequentialPostedPrice gapLaw σ p,
    sequentialPostedPriceRevenue_nonneg gapLaw σ hp⟩

/-! ## An unbounded law -/

/-- Value `4 ^ k` with probability `2⁻¹ ^ (k + 1)`. -/
private noncomputable def heavy : Measure ℝ :=
  Measure.sum fun k : ℕ => ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • Measure.dirac ((4 : ℝ) ^ k)

private instance : IsProbabilityMeasure heavy := by
  constructor
  rw [heavy, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one, pow_succ]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]

private theorem heavy_real_Ici_ge (k : ℕ) :
    (1 / 2 : ℝ) ^ (k + 1) ≤ heavy.real (Ici ((4 : ℝ) ^ k)) := by
  have hle : (2 : ℝ≥0∞)⁻¹ ^ (k + 1) ≤ heavy (Ici ((4 : ℝ) ^ k)) := by
    rw [heavy, Measure.sum_apply _ measurableSet_Ici]
    refine le_trans ?_ (le_tsum _ k)
    simp [Measure.dirac_apply' _ measurableSet_Ici]
  have := ENNReal.toReal_mono (measure_ne_top heavy _) hle
  rw [measureReal_def]
  simpa [ENNReal.toReal_pow, ENNReal.toReal_inv] using this

/-- At the heavy-tailed law with one bidder both benchmarks are `⊤`: the price `4 ^ k` earns at
least `2 ^ (k - 1)`, so the receipts are unbounded. -/
example : anonymousPricingBenchmark (fun _ : Fin 1 => heavy) = ⊤ ∧
    sequentialPostedPriceBenchmark (fun _ : Fin 1 => heavy) = ⊤ := by
  have hunb : ¬ BddAbove ((fun p => ∫ v, anonymousReceipt p v
      ∂Measure.pi (fun _ : Fin 1 => heavy)) '' Ici 0) := by
    rintro ⟨M, hM⟩
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * M) (by norm_num : (1 : ℝ) < 2)
    have hmem := hM ⟨(4 : ℝ) ^ k, mem_Ici.mpr (by positivity), rfl⟩
    dsimp only at hmem
    rw [expectedAnonymousRevenue_eq, Fin.prod_univ_one] at hmem
    have hcompl : 1 - heavy.real (Iio ((4 : ℝ) ^ k)) = heavy.real (Ici ((4 : ℝ) ^ k)) := by
      rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ]
    rw [hcompl] at hmem
    have hge := heavy_real_Ici_ge k
    have h4 : (4 : ℝ) ^ k * (1 / 2) ^ (k + 1) = 2 ^ k / 2 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      norm_num [div_eq_mul_inv]
    have hpos : (0 : ℝ) ≤ 4 ^ k := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hge hpos]
  have hap : anonymousPricingBenchmark (fun _ : Fin 1 => heavy) = ⊤ := by
    rw [anonymousPricingBenchmark_eq, ite_eq_right hunb]
  exact ⟨hap, top_le_iff.mp
    (hap ▸ anonymousPricingBenchmark_le_sequentialPostedPriceBenchmark _)⟩

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.setOf_isFirstAcceptor_eq_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SingleItemPricing.setOf_isFirstAcceptor_eq_pi

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.measurableSet_setOf_isFirstAcceptor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SingleItemPricing.measurableSet_setOf_isFirstAcceptor

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.measurable_sequentialPostedPrice_pay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SingleItemPricing.measurable_sequentialPostedPrice_pay

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integrable_sequentialPostedPrice_pay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SingleItemPricing.integrable_sequentialPostedPrice_pay

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integrable_sum_pay_sequentialPostedPrice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SingleItemPricing.integrable_sum_pay_sequentialPostedPrice

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.sequentialPostedPriceRevenue_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SingleItemPricing.sequentialPostedPriceRevenue_nonneg

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.measureReal_setOf_isFirstAcceptor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SingleItemPricing.measureReal_setOf_isFirstAcceptor

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.sequentialPostedPriceRevenue_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SingleItemPricing.sequentialPostedPriceRevenue_eq

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.sequentialPostedPriceRevenue_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SingleItemPricing.sequentialPostedPriceRevenue_const

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.sequentialPostedPriceRevenue_const_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SingleItemPricing.sequentialPostedPriceRevenue_const_eq

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.anonymousPricingBenchmark_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SingleItemPricing.anonymousPricingBenchmark_eq

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.anonymousPricingBenchmark_lt_top_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SingleItemPricing.anonymousPricingBenchmark_lt_top_iff

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.sequentialPostedPriceBenchmarkAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SingleItemPricing.sequentialPostedPriceBenchmarkAt_eq

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.sequentialPostedPriceBenchmark_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SingleItemPricing.sequentialPostedPriceBenchmark_eq

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.sequentialPostedPriceBenchmarkAt_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SingleItemPricing.sequentialPostedPriceBenchmarkAt_le

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.anonymousPricingBenchmark_le_sequentialPostedPriceBenchmarkAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SingleItemPricing.anonymousPricingBenchmark_le_sequentialPostedPriceBenchmarkAt

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.anonymousPricingBenchmark_le_sequentialPostedPriceBenchmark' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SingleItemPricing.anonymousPricingBenchmark_le_sequentialPostedPriceBenchmark
