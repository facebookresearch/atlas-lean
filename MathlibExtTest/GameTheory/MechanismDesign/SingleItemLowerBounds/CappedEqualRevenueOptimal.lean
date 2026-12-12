/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.CappedEqualRevenueOptimal

/-! Tests for the optimal revenue of the capped equal-revenue instance.

* `H = 4`: the curves at sample quantiles; at `q = 1/8` the price of the quantile is the highest
  value `4`, which sells with probability `1/4` (the atom), not `1/8`, so posting `4` receives `1`
  while the curve value is `1/2`, the revenue of posting `4` with probability `1/2`; at `q = 0`
  the price of the quantile is `0`. Then the optimal quantiles `(1/4, 3/4)`, the optimum `7/4` and
  its ratio to the anonymous benchmarks, which equal `1`.
* `H = 1`: bidder `0`'s law is the point mass at `1`, the curve is `q`, the kink `1 / H` is at
  `1`, and the ex ante value and the optimum are `1`.
* Controls: swapping the two quantiles, or splitting them evenly, gives less than `7/4`; the
  revenue `2` is not attained; the stronger claim that no mechanism beats the best anonymous price
  fails, since the optimum `7/4` exceeds `1`.
-/

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation (exAnteValues exAnteRevenue)

namespace MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.CappedEqualRevenueOptimal

/-! ### The case `H = 4` -/

-- Bidder `0`'s curve `min (4 q) 1` below and above the kink at `q = 1/4`, bidder `1`'s curve `q`.
example : revenueCurve (cappedEqualRevenueLaw 4) (1 / 8) = 1 / 2 := by
  rw [revenueCurve_cappedEqualRevenueLaw (by norm_num) ⟨by norm_num, by norm_num⟩]
  norm_num

example : revenueCurve (cappedEqualRevenueLaw 4) (1 / 2) = 1 := by
  rw [revenueCurve_cappedEqualRevenueLaw (by norm_num) ⟨by norm_num, by norm_num⟩]
  norm_num

example : revenueCurve (Measure.dirac (1 : ℝ)) (1 / 2) = 1 / 2 :=
  revenueCurve_dirac_one ⟨by norm_num, by norm_num⟩

-- The top atom has mass `1 / 4`.
example : (cappedEqualRevenueLaw 4).real {4} = 1 / 4 :=
  cappedEqualRevenueLaw_real_singleton (by norm_num)

-- The quantile `q = 1/8 < 1/H`: its price is the highest value `4`, posting `4` sells with
-- probability `1/4`, not `1/8`, and receives `1`; the curve value `1/8 · 4 = 1/2` is the revenue
-- of posting `4` with probability `1/2 = H q` and making no offer otherwise.
example : quantilePrice (cappedEqualRevenueLaw 4) (1 / 8) = 4 ∧
    acceptProb (cappedEqualRevenueLaw 4) 4 = 1 / 4 ∧
    revenueCurve (cappedEqualRevenueLaw 4) (1 / 8) = 1 / 2 ∧
    4 * acceptProb (cappedEqualRevenueLaw 4) 4 = 1 ∧
    1 / 2 * (4 * acceptProb (cappedEqualRevenueLaw 4) 4) =
      revenueCurve (cappedEqualRevenueLaw 4) (1 / 8) := by
  have hR : revenueCurve (cappedEqualRevenueLaw 4) (1 / 8) = 1 / 2 := by
    rw [revenueCurve_cappedEqualRevenueLaw (by norm_num) ⟨by norm_num, by norm_num⟩]
    norm_num
  have hA : acceptProb (cappedEqualRevenueLaw 4) 4 = 1 / 4 :=
    cappedEqualRevenueLaw_real_Ici (by norm_num) le_rfl
  have hQ : quantilePrice (cappedEqualRevenueLaw 4) (1 / 8) = 4 := by
    have h := hR
    rw [revenueCurve] at h
    linarith
  refine ⟨hQ, hA, hR, ?_, ?_⟩
  · rw [hA]; norm_num
  · rw [hA, hR]; norm_num

-- At `q = 0` the price of the quantile is `0` (real-supremum convention), not `4`.
example : quantilePrice (cappedEqualRevenueLaw 4) 0 = 0 := by
  have h : {v : ℝ | (0 : ℝ) ≤ acceptProb (cappedEqualRevenueLaw 4) v} = univ :=
    eq_univ_of_forall fun v => acceptProb_nonneg v
  rw [quantilePrice, h, Real.sSup_univ]

/-- The raw revenue curves of the instance with cap `4`. -/
private noncomputable abbrev R4 : Fin 2 → ℝ → ℝ :=
  fun i q => q * sSup {v | q ≤ (cappedEqualRevenueLaws 4 i).real (Ici v)}

private theorem R4_val (q : Fin 2 → ℝ) (h0 : q 0 ∈ Icc (0 : ℝ) 1) (h1 : q 1 ∈ Icc (0 : ℝ) 1) :
    ∑ i, R4 i (q i) = min (4 * q 0) 1 + q 1 := by
  rw [Fin.sum_univ_two]
  exact congrArg₂ (· + ·) (revenueCurve_cappedEqualRevenueLaw (by norm_num) h0)
    (revenueCurve_dirac_one h1)

-- The ex ante revenue is `7 / 4`, attained at quantile `1/4` for bidder `0` and `3/4` for
-- bidder `1`.
example : exAnteRevenue R4 = 7 / 4 := by
  rw [exAnteRevenue_cappedEqualRevenue (by norm_num)]
  norm_num

example : ∑ i, R4 i (![1 / 4, 3 / 4] i) = 7 / 4 := by
  rw [R4_val _ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩]
  norm_num

-- Controls: the swapped quantiles `(3/4, 1/4)` give `5/4` and the even split gives `3/2`.
example : ∑ i, R4 i (![3 / 4, 1 / 4] i) = 5 / 4 := by
  rw [R4_val _ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩]
  norm_num

example : ∑ i, R4 i (![1 / 2, 1 / 2] i) = 3 / 2 := by
  rw [R4_val _ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩]
  norm_num

/-- The optimum with cap `4` is `7 / 4`, in the class with incentive compatibility on `[0, ∞)`. -/
theorem optimum_four :
    IsGreatest {r : ℝ | ∃ p x : (Fin 2 → ℝ) → Fin 2 → ℝ,
      (∀ i, Measurable fun t => p t i) ∧ (∀ t i, p t i ∈ Icc (0 : ℝ) 1) ∧
      (∀ t, ∑ i, p t i ≤ 1) ∧
      (∀ i, Integrable (fun t => x t i) (Measure.pi (cappedEqualRevenueLaws 4))) ∧
      (∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi (cappedEqualRevenueLaws 4)) p i)
        (interimPayment (Measure.pi (cappedEqualRevenueLaws 4)) x i) 0 b) ∧
      (∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi (cappedEqualRevenueLaws 4)) p i)
        (interimPayment (Measure.pi (cappedEqualRevenueLaws 4)) x i) 0) ∧
      r = ∫ t, ∑ i, x t i ∂(Measure.pi (cappedEqualRevenueLaws 4))} (7 / 4) := by
  have h := isGreatest_cappedEqualRevenue_revenue (H := 4) (by norm_num)
  rwa [show (2 : ℝ) - 1 / 4 = 7 / 4 by norm_num] at h

-- The optimum `7 / 4` is `7 / 4` times the anonymous pricing and anonymous reserve benchmarks.
example : anonymousPricingBenchmark (cappedEqualRevenueLaws 4) = 1 ∧
    anonymousReserveBenchmark (cappedEqualRevenueLaws 4) = 1 :=
  ⟨(cappedEqualRevenue_exact_benchmarks (by norm_num)).1,
    (cappedEqualRevenue_exact_benchmarks (by norm_num)).2.1⟩

-- Failed stronger control: no admissible mechanism earning more than the best anonymous price `1`
-- is false, since the optimum `7 / 4` is admissible.
example : ¬ ∀ r ∈ {r : ℝ | ∃ p x : (Fin 2 → ℝ) → Fin 2 → ℝ,
      (∀ i, Measurable fun t => p t i) ∧ (∀ t i, p t i ∈ Icc (0 : ℝ) 1) ∧
      (∀ t, ∑ i, p t i ≤ 1) ∧
      (∀ i, Integrable (fun t => x t i) (Measure.pi (cappedEqualRevenueLaws 4))) ∧
      (∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi (cappedEqualRevenueLaws 4)) p i)
        (interimPayment (Measure.pi (cappedEqualRevenueLaws 4)) x i) 0 b) ∧
      (∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi (cappedEqualRevenueLaws 4)) p i)
        (interimPayment (Measure.pi (cappedEqualRevenueLaws 4)) x i) 0) ∧
      r = ∫ t, ∑ i, x t i ∂(Measure.pi (cappedEqualRevenueLaws 4))}, r ≤ 1 := by
  intro h
  have := h _ optimum_four.1
  norm_num at this

-- Control: the revenue `2` is not attained with cap `4`.
example : ¬ IsGreatest {r : ℝ | ∃ p x : (Fin 2 → ℝ) → Fin 2 → ℝ,
      (∀ i, Measurable fun t => p t i) ∧ (∀ t i, p t i ∈ Icc (0 : ℝ) 1) ∧
      (∀ t, ∑ i, p t i ≤ 1) ∧
      (∀ i, Integrable (fun t => x t i) (Measure.pi (cappedEqualRevenueLaws 4))) ∧
      (∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi (cappedEqualRevenueLaws 4)) p i)
        (interimPayment (Measure.pi (cappedEqualRevenueLaws 4)) x i) 0 b) ∧
      (∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi (cappedEqualRevenueLaws 4)) p i)
        (interimPayment (Measure.pi (cappedEqualRevenueLaws 4)) x i) 0) ∧
      r = ∫ t, ∑ i, x t i ∂(Measure.pi (cappedEqualRevenueLaws 4))} 2 := by
  intro h
  have := optimum_four.2 h.1
  norm_num at this

/-! ### The case `H = 1` -/

-- With cap `1`, bidder `0`'s curve is `min q 1 = q`, and the optimum is `1`.
example {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) : revenueCurve (cappedEqualRevenueLaw 1) q = q := by
  rw [revenueCurve_cappedEqualRevenueLaw le_rfl hq, one_mul, min_eq_left hq.2]

example : (cappedEqualRevenueLaw 1).real {1} = 1 := by
  rw [cappedEqualRevenueLaw_real_singleton le_rfl]
  norm_num

example : quantilePrice (cappedEqualRevenueLaw 1) (1 / 2) = 1 := by
  have h := revenueCurve_cappedEqualRevenueLaw (H := 1) le_rfl (q := 1 / 2)
    ⟨by norm_num, by norm_num⟩
  rw [revenueCurve] at h
  norm_num at h
  linarith

example : exAnteRevenue (fun i q =>
    q * sSup {v | q ≤ (cappedEqualRevenueLaws 1 i).real (Ici v)}) = 1 := by
  rw [exAnteRevenue_cappedEqualRevenue le_rfl]
  norm_num

example : (1 : ℝ) ∈ {r : ℝ | ∃ p x : (Fin 2 → ℝ) → Fin 2 → ℝ,
      (∀ i, Measurable fun t => p t i) ∧ (∀ t i, p t i ∈ Icc (0 : ℝ) 1) ∧
      (∀ t, ∑ i, p t i ≤ 1) ∧
      (∀ i, Integrable (fun t => x t i) (Measure.pi (cappedEqualRevenueLaws 1))) ∧
      (∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi (cappedEqualRevenueLaws 1)) p i)
        (interimPayment (Measure.pi (cappedEqualRevenueLaws 1)) x i) 0 b) ∧
      (∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi (cappedEqualRevenueLaws 1)) p i)
        (interimPayment (Measure.pi (cappedEqualRevenueLaws 1)) x i) 0) ∧
      r = ∫ t, ∑ i, x t i ∂(Measure.pi (cappedEqualRevenueLaws 1))} := by
  have h := (isGreatest_cappedEqualRevenue_revenue (H := 1) le_rfl).1
  rwa [show (2 : ℝ) - 1 / 1 = 1 by norm_num] at h

/-! ### Over the family -/

-- The optimal revenues `2 - 1 / H` approach `2` without attaining it.
example : IsLUB ((fun H : ℝ => 2 - 1 / H) '' Ici 1) 2 := isLUB_cappedEqualRevenue_optimum.1

example : (2 : ℝ) ∉ (fun H : ℝ => 2 - 1 / H) '' Ici 1 := isLUB_cappedEqualRevenue_optimum.2

/-! ### Axiom guards -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.isGreatest_cappedEqualRevenue_revenue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isGreatest_cappedEqualRevenue_revenue

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.isGreatest_cappedEqualRevenue_revenue_of_slices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isGreatest_cappedEqualRevenue_revenue_of_slices

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.isGreatest_cappedEqualRevenue_revenue_carrier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isGreatest_cappedEqualRevenue_revenue_carrier

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.exAnteRevenue_cappedEqualRevenue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exAnteRevenue_cappedEqualRevenue

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.isLUB_cappedEqualRevenue_optimum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isLUB_cappedEqualRevenue_optimum

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.CappedEqualRevenueOptimal.0.MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.CappedEqualRevenueOptimal.optimum_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms optimum_four

end MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.CappedEqualRevenueOptimal
