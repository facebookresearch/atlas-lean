/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.DiscreteBernoulliPrior
public import MathlibExt.GameTheory.MechanismDesign.GeometricPricing
public import MathlibExt.GameTheory.MechanismDesign.SequentialPostedPriceRevenue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A discrete boundary for comparing anonymous and sequential posted prices

Bidder `i` independently has value `2^(i+2)` with probability `2^(-(i+2))`, and zero
otherwise. Anonymous pricing earns at most two by the union bound and the geometric tail.
Personalized offers at the high values earn at least `n/2` in any fixed order. Concavity
of each polygonal revenue curve is therefore not sufficient for a bounded SPM/AP gap.
This does not contradict approximation results for continuous regular distributions:
these laws are atomic, and their raw quantile revenue curves are not concave.
-/

@[expose] public section

open MeasureTheory Set Finset
open scoped ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-- Marginal laws for `n` independent two-point buyers. -/
noncomputable def geometricBernoulli (n : ℕ) (i : Fin n) : Measure ℝ :=
  reciprocalBernoulli (geometricHigh i)

instance geometricBernoulli_isProbabilityMeasure (n : ℕ) (i : Fin n) :
    IsProbabilityMeasure (geometricBernoulli n i) :=
  isProbabilityMeasure_reciprocalBernoulli (one_lt_geometricHigh i)

/-- Each marginal agrees with a finite prior that has a concave interpolated revenue curve,
although the law is not absolutely continuous and its raw quantile revenue is not concave. -/
theorem geometricBernoulli_polygonal_boundary {n : ℕ} (i : Fin n) :
    let h := geometricHigh i
    let P := reciprocalBernoulliPrior h (one_lt_geometricHigh i)
    (∀ j, (geometricBernoulli n i).real {P.value j} = P.mass j) ∧
      P.IsRevenueCurve (reciprocalBernoulliPolygon h) ∧
      ConcaveOn ℝ (Set.Icc 0 1) (reciprocalBernoulliPolygon h) ∧
      ¬ (geometricBernoulli n i).AbsolutelyContinuous volume ∧
      ¬ ConcaveOn ℝ (Set.Icc 0 1) (fun q => q * reciprocalBernoulliUpperQuantile h q) :=
  ⟨reciprocalBernoulliPrior_mass_eq (one_lt_geometricHigh i),
    reciprocalBernoulliPrior_isRevenueCurve (one_lt_geometricHigh i),
    reciprocalBernoulliPolygon_concave _,
    reciprocalBernoulli_not_absolutelyContinuous (one_lt_geometricHigh i),
    reciprocalBernoulli_rawRevenue_not_concave (one_lt_geometricHigh i)⟩

private theorem geometricBernoulli_real_Iio {n : ℕ} (i : Fin n) {p : ℝ} (hp : 0 < p) :
    (geometricBernoulli n i).real (Iio p) =
      1 - if p ≤ geometricHigh i then geometricMass i else 0 := by
  rw [geometricBernoulli, reciprocalBernoulli_real_apply (one_lt_geometricHigh i) measurableSet_Iio]
  by_cases h : p ≤ geometricHigh i
  · simp [h, hp, geometricMass, not_lt.mpr h]
  · simp [h, hp, lt_of_not_ge h]

private theorem geometricBernoulli_real_Ici_high {n : ℕ} (i : Fin n) :
    (geometricBernoulli n i).real (Ici (geometricHigh i)) = geometricMass i := by
  have hp := zero_lt_one.trans (one_lt_geometricHigh i)
  rw [geometricBernoulli, reciprocalBernoulli_real_apply (one_lt_geometricHigh i) measurableSet_Ici]
  simp [not_le.mpr hp, geometricMass]

/-- Every nonnegative anonymous offer earns at most two under the product law. -/
theorem geometricBernoulli_anonymousRevenue_le (n : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    (∫ b, anonymousReceipt p b ∂Measure.pi (geometricBernoulli n)) ≤ 2 := by
  rw [expectedAnonymousRevenue_eq]
  rcases hp.eq_or_lt with hzero | hpos
  · simp [← hzero]
  let a : Fin n → ℝ := fun i => if p ≤ geometricHigh i then geometricMass i else 0
  have ht : ∀ i, (geometricBernoulli n i).real (Iio p) = 1 - a i :=
    fun i => geometricBernoulli_real_Iio i hpos
  simp only [ht]
  have ha : ∀ i, a i ∈ Icc (0 : ℝ) 1 := by
    intro i
    dsimp [a]
    split_ifs
    · exact ⟨(geometricMass_pos i).le, (geometricMass_lt_one i).le⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hu := one_sub_sum_le_prod_one_sub univ a (fun i _ => ha i)
  have hle : 1 - (∏ i, (1 - a i)) ≤ ∑ i, a i := by linarith
  exact (mul_le_mul_of_nonneg_left hle hp).trans (mul_sum_geometricMass_ge n hp)

/-- Personalized high offers earn at least one half per buyer, whatever the fixed order. -/
theorem geometricBernoulli_sequentialRevenue_ge (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (n : ℝ) / 2 ≤ sequentialPostedPriceRevenue (geometricBernoulli n) σ
      (fun i => geometricHigh i) := by
  rw [sequentialPostedPriceRevenue_eq]
  have ht (i : Fin n) : (geometricBernoulli n i).real (Iio (geometricHigh i)) =
      1 - geometricMass i := by
    rw [geometricBernoulli_real_Iio i (zero_lt_one.trans (one_lt_geometricHigh i))]
    simp
  simp only [ht, geometricBernoulli_real_Ici_high, ← mul_assoc,
    geometricHigh_mul_geometricMass, one_mul]
  calc
    (n : ℝ) / 2 = ∑ _ : Fin n, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      let s := univ.filter (fun j => σ.symm j < σ.symm i)
      have hu := one_sub_sum_le_prod_one_sub s (fun j => geometricMass j.val)
        (fun j _ => ⟨(geometricMass_pos j).le, (geometricMass_lt_one j).le⟩)
      have hs : ∑ j ∈ s, geometricMass j.val ≤ ∑ j : Fin n, geometricMass j.val :=
        sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun j _ _ => (geometricMass_pos j).le)
      exact (show (1 / 2 : ℝ) ≤ 1 - ∑ j ∈ s, geometricMass j.val by
        linarith [sum_geometricMass_le n]).trans hu

/-- The anonymous-pricing benchmark is bounded by two for every number of buyers. -/
theorem geometricBernoulli_anonymousBenchmark_le (n : ℕ) :
    anonymousPricingBenchmark (geometricBernoulli n) ≤ 2 := by
  apply (anonymousPricingBenchmark_le_iff (geometricBernoulli n)).mpr
  intro p hp
  simpa using ENNReal.ofReal_le_ofReal (geometricBernoulli_anonymousRevenue_le n hp)

/-- Even a fixed order of sequential offers witnesses the growing revenue gap. -/
theorem geometricBernoulli_sequentialBenchmarkAt_ge (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ENNReal.ofReal ((n : ℝ) / 2) ≤ sequentialPostedPriceBenchmarkAt (geometricBernoulli n) σ :=
  (ENNReal.ofReal_le_ofReal (geometricBernoulli_sequentialRevenue_ge n σ)).trans
    (ofReal_sequentialPostedPriceRevenue_le_benchmarkAt _ σ
      (p := fun i => geometricHigh i) (fun i => (zero_lt_one.trans (one_lt_geometricHigh i)).le))

/-- The explicit personalized offers exceed any proposed multiple of the AP benchmark.
The witness is a feasible, DSIC, ex-post IR mechanism in the parent pricing API. -/
theorem exists_geometricBernoulli_highOffer_gt_mul_anonymous (C : ℝ) (hC : 0 ≤ C) :
    ∃ n, ENNReal.ofReal C * anonymousPricingBenchmark (geometricBernoulli n) <
      ENNReal.ofReal (sequentialPostedPriceRevenue (geometricBernoulli n) 1
        (fun i => geometricHigh i)) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * C)
  refine ⟨n, ?_⟩
  calc
    _ ≤ ENNReal.ofReal C * 2 :=
      mul_le_mul_of_nonneg_left (geometricBernoulli_anonymousBenchmark_le n) zero_le
    _ = ENNReal.ofReal (C * 2) := by simp [ENNReal.ofReal_mul hC]
    _ < ENNReal.ofReal ((n : ℝ) / 2) := by
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.2 (by linarith)
    _ ≤ _ := ENNReal.ofReal_le_ofReal (geometricBernoulli_sequentialRevenue_ge n 1)

/-- No nonnegative real constant bounds SPM by a multiple of AP for these two-point laws. -/
theorem exists_geometricBernoulli_sequentialBenchmark_gt_mul_anonymous (C : ℝ) (hC : 0 ≤ C) :
    ∃ n, ENNReal.ofReal C * anonymousPricingBenchmark (geometricBernoulli n) <
      sequentialPostedPriceBenchmark (geometricBernoulli n) := by
  obtain ⟨n, hn⟩ := exists_geometricBernoulli_highOffer_gt_mul_anonymous C hC
  exact ⟨n, hn.trans_le ((ofReal_sequentialPostedPriceRevenue_le_benchmarkAt
    (geometricBernoulli n) 1
    (fun i => (zero_lt_one.trans (one_lt_geometricHigh i)).le)).trans
      (sequentialPostedPriceBenchmarkAt_le _ 1))⟩

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
