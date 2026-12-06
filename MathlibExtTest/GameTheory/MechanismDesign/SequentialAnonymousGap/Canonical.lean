/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.Canonical

/-! # Theorem 1 for the library benchmarks: client checks

End to end with the library objects only: the `ℝ≥0∞` benchmarks of `sequentialPostedPrice`
and of anonymous pricing, `IsRegular`, and `cStar`. The zero case: a zero anonymous benchmark
forces a zero sequential benchmark, shown in general and for a buyer whose value is `0`. -/

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap

-- The supremum statement for the library benchmarks.
example : IsLUB benchmarkRatios AnonymousPricingConstant.cStar := isLUB_benchmarkRatios

-- The constant is the one of the anonymous pricing constant module, by definition.
example : (cStar : ℝ) = AnonymousPricingConstant.cStar := rfl
example : (Q : ℝ → ℝ) = AnonymousPricingConstant.Q := rfl

-- Upper bound on a concrete family: one triangular law and the limiting triangular law
-- `TRI(∞)` (`equalRevenueLaw`).
example : sequentialPostedPriceBenchmark
      (fun i : Fin 2 => if i = 0 then triLaw 4 (1 / 4) else equalRevenueLaw) ≤
    ENNReal.ofReal AnonymousPricingConstant.cStar * anonymousPricingBenchmark
      (fun i : Fin 2 => if i = 0 then triLaw 4 (1 / 4) else equalRevenueLaw) := by
  have hprob : ∀ i : Fin 2, IsProbabilityMeasure
      ((fun i : Fin 2 => if i = 0 then triLaw 4 (1 / 4) else equalRevenueLaw) i) := by
    intro i; dsimp only; split_ifs <;> infer_instance
  have hreg : ∀ i : Fin 2,
      IsRegularLaw ((fun i : Fin 2 => if i = 0 then triLaw 4 (1 / 4) else equalRevenueLaw) i) := by
    intro i; dsimp only; split_ifs
    · exact isRegularLaw_triLaw (by norm_num) (by norm_num) (by norm_num)
    · exact isRegularLaw_equalRevenueLaw
  exact sequentialPostedPriceBenchmark_le_cStar_mul _ (fun i => (hreg i).nonneg)
    (fun i => (hreg i).concave)

-- The library sequential revenue at the identity order is the list formula.
example (μ : Fin 3 → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (p : Fin 3 → ℝ) :
    sequentialPostedPriceRevenue μ 1 p = seqRevenue μ (List.finRange 3) p := by
  rw [sequentialPostedPriceRevenue_eq_seqRevenue]; simp

-- For every `ε > 0` some family has anonymous benchmark exactly `1` and sequential benchmark
-- at least `cStar - ε`.
example : ∀ ε > 0, ∃ (n : ℕ) (μ : Fin n → Measure ℝ), (∀ i, IsProbabilityMeasure (μ i)) ∧
    (∀ i, μ i (Iio 0) = 0) ∧ (∀ i, IsRegular (μ i)) ∧ anonymousPricingBenchmark μ = 1 ∧
    ENNReal.ofReal (AnonymousPricingConstant.cStar - ε) ≤ sequentialPostedPriceBenchmark μ :=
  fun _ hε => exists_benchmark_family hε

-- A zero anonymous benchmark forces a zero sequential benchmark, and the extended quotient is
-- then `0 / 0 = 0`.
example {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (h0 : ∀ i, μ i (Iio 0) = 0) (hreg : ∀ i, IsRegular (μ i))
    (hA : anonymousPricingBenchmark μ = 0) :
    sequentialPostedPriceBenchmark μ = 0 ∧
      (sequentialPostedPriceBenchmark μ / anonymousPricingBenchmark μ).toReal = 0 := by
  have hS : sequentialPostedPriceBenchmark μ = 0 := by
    have h := sequentialPostedPriceBenchmark_le_cStar_mul μ h0 hreg
    rw [hA, mul_zero] at h
    exact le_antisymm h zero_le
  exact ⟨hS, by simp [hS, hA]⟩

/-! ### A point mass at `0`: zero anonymous and sequential benchmarks -/

-- A buyer whose value is `0` accepts the price `0` (the tie buys) and refuses every positive price.
lemma acceptProb_dirac_zero (v : ℝ) :
    acceptProb (Measure.dirac (0 : ℝ)) v = if v ≤ 0 then 1 else 0 := by
  simp only [acceptProb, Measure.real, Measure.dirac_apply' _ measurableSet_Ici, Set.indicator,
    mem_Ici, Pi.one_apply]
  split_ifs <;> simp

example : acceptProb (Measure.dirac (0 : ℝ)) 0 = 1 := by simp [acceptProb_dirac_zero]

lemma quantilePrice_dirac_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    quantilePrice (Measure.dirac (0 : ℝ)) q = 0 := by
  have h : {v : ℝ | q ≤ acceptProb (Measure.dirac (0 : ℝ)) v} = Iic 0 := by
    ext v
    rw [mem_ofPred_eq, acceptProb_dirac_zero, mem_Iic]
    split_ifs with hv
    · exact iff_of_true hq1 hv
    · exact iff_of_false (by linarith) hv
  rw [quantilePrice, h, csSup_Iic]

-- Its raw revenue curve is `0` on `(0, 1]`, so it is regular.
lemma isRegular_dirac_zero : IsRegular (Measure.dirac (0 : ℝ)) := by
  have h : EqOn (fun _ => (0 : ℝ)) (revenueCurve (Measure.dirac (0 : ℝ))) (Ioc 0 1) :=
    fun q hq => by
      simp [revenueCurve, quantilePrice_dirac_zero hq.1 hq.2]
  exact (concaveOn_const (0 : ℝ) (convex_Ioc 0 1)).congr h

lemma dirac_zero_Iio_zero : Measure.dirac (0 : ℝ) (Iio 0) = 0 := by
  simp [Measure.dirac_apply' _ measurableSet_Iio]

-- Every common price `p ≥ 0` earns `0`: at `p = 0` the item sells for `0`, above it nobody buys.
lemma anonymousPricingBenchmark_dirac_zero :
    anonymousPricingBenchmark (fun _ : Fin 1 => Measure.dirac (0 : ℝ)) = 0 := by
  refine le_antisymm (iSup₂_le fun p hp => ?_) zero_le
  rw [integral_anonymousReceipt_eq, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
  rcases (mem_Ici.1 hp).eq_or_lt with rfl | hp0
  · simp [anonymousRevenue]
  · have h1 : refuseProb (Measure.dirac (0 : ℝ)) p = 1 := by
      simp [refuseProb, Measure.real, Measure.dirac_apply' _ measurableSet_Iio, hp0]
    simp [anonymousRevenue, h1]

-- Hence the sequential benchmark is `0` too, the extended quotient is `0 / 0 = 0`, and the family
-- is not among the ratios of `isLUB_benchmarkRatios`, which require `0 < AP`.
example :
    sequentialPostedPriceBenchmark (fun _ : Fin 1 => Measure.dirac (0 : ℝ)) = 0 ∧
      (sequentialPostedPriceBenchmark (fun _ : Fin 1 => Measure.dirac (0 : ℝ)) /
        anonymousPricingBenchmark (fun _ : Fin 1 => Measure.dirac (0 : ℝ))).toReal = 0 ∧
      ¬ 0 < anonymousPricingBenchmark (fun _ : Fin 1 => Measure.dirac (0 : ℝ)) := by
  have h := sequentialPostedPriceBenchmark_le_cStar_mul (fun _ : Fin 1 => Measure.dirac (0 : ℝ))
    (fun _ => dirac_zero_Iio_zero) (fun _ => isRegular_dirac_zero)
  rw [anonymousPricingBenchmark_dirac_zero, mul_zero] at h
  have hS := le_antisymm h zero_le
  refine ⟨hS, by simp [hS, anonymousPricingBenchmark_dirac_zero], ?_⟩
  rw [anonymousPricingBenchmark_dirac_zero]; exact lt_irrefl 0
