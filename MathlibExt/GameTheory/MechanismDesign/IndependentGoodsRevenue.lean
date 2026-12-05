/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Prod
public import MathlibExt.GameTheory.MechanismDesign.ScalarSellingRevenue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separate selling of two independent goods

For one additive buyer whose two item values are independent, the optimal revenue is at most
twice the revenue of selling the items separately: Sergiu Hart and Noam Nisan, *Approximate
Revenue Maximization with Multiple Items*, [arXiv:1204.1846v2](https://arxiv.org/abs/1204.1846v2),
Theorem 1 (p. 5), with the direct proof of §4.1 (p. 17) (Theorem A and §3 in later arXiv
versions).

The proof follows §4.1: fix the second value `y`, subtract the expected value `y · q₂(x, y)`
of the second good from the payment to obtain a one-good mechanism, and bound the regions
`x ≥ y` and `y ≥ x` separately, counting the diagonal in both. That separate revenue equals
the sum of the two one-good revenues is also from the source (§2.2, p. 10). This file's own
contributions are the Lean formulation of separate revenue as a supremum over explicit
posted-price mechanisms, and the treatment of possibly infinite revenues as a bound on a sum of
two nonnegative integrals, without subtraction. Neither marginal needs a finite mean.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace MathlibExt.GameTheory.MechanismDesign

/-- The value of a pair of allocation probabilities to a buyer with additive values for two
items. -/
def twoGoodValue (x : ℝ≥0 × ℝ≥0) (a : AllocationProbability × AllocationProbability) : ℝ :=
  (x.1 : ℝ) * (a.1 : ℝ) + (x.2 : ℝ) * (a.2 : ℝ)

/-- Given two feasible allocation marginals, the probabilities of neither, only the first,
only the second, and both form a lottery and have the stated marginals. -/
theorem twoGood_marginals_realizable (a : AllocationProbability × AllocationProbability) :
    ∃ p₀ p₁ p₂ p₁₂ : ℝ, 0 ≤ p₀ ∧ 0 ≤ p₁ ∧ 0 ≤ p₂ ∧ 0 ≤ p₁₂ ∧
      p₀ + p₁ + p₂ + p₁₂ = 1 ∧ p₁ + p₁₂ = (a.1 : ℝ) ∧ p₂ + p₁₂ = (a.2 : ℝ) := by
  refine ⟨(1 - a.1) * (1 - a.2), a.1 * (1 - a.2), (1 - a.1) * a.2, a.1 * a.2,
    mul_nonneg (sub_nonneg.mpr a.1.2.2) (sub_nonneg.mpr a.2.2.2),
    mul_nonneg a.1.2.1 (sub_nonneg.mpr a.2.2.2),
    mul_nonneg (sub_nonneg.mpr a.1.2.2) a.2.2.1, mul_nonneg a.1.2.1 a.2.2.1, ?_, ?_, ?_⟩ <;>
    ring

/-- The one-item mechanism at a fixed second report `y`. Its payment subtracts the expected
value `y · q₂` of the second good's allocation, so a deviation holding that report fixed
preserves utility. -/
def firstGoodSlice (M : MeasurableSellingMechanism twoGoodValue) (y : ℝ≥0) :
    MeasurableSellingMechanism scalarValue where
  alloc x := (M.alloc (x, y)).1
  payment x := M.payment (x, y) - (y : ℝ) * ((M.alloc (x, y)).2 : ℝ)
  measurable_alloc := M.measurable_alloc.fst.comp measurable_prodMk_right
  measurable_payment := (M.measurable_payment.comp measurable_prodMk_right).sub
    (measurable_const.mul (M.measurable_alloc.snd.subtype_coe.comp measurable_prodMk_right))
  dsic x r := by
    simpa only [scalarValue, twoGoodValue, sub_sub_eq_add_sub] using M.dsic (x, y) (r, y)
  ir x := by
    simpa only [scalarValue, twoGoodValue, sub_sub_eq_add_sub] using M.ir (x, y)

private def swapGoods (M : MeasurableSellingMechanism twoGoodValue) :
    MeasurableSellingMechanism twoGoodValue where
  alloc z := (M.alloc z.swap).swap
  payment z := M.payment z.swap
  measurable_alloc := measurable_swap.comp (M.measurable_alloc.comp measurable_swap)
  measurable_payment := M.measurable_payment.comp measurable_swap
  dsic x r := by
    simpa [twoGoodValue, add_comm] using M.dsic x.swap r.swap
  ir x := by
    simpa [twoGoodValue, add_comm] using M.ir x.swap

private theorem scalarValue_nonneg (x : ℝ≥0) (a : AllocationProbability) :
    0 ≤ scalarValue x a := mul_nonneg x.coe_nonneg a.2.1

private theorem payment_le_slice_add (M : MeasurableSellingMechanism twoGoodValue) (x y : ℝ≥0) :
    M.payment (x, y) ≤
      ((firstGoodSlice M y).normalize 0 scalarValue_nonneg).payment x + (y : ℝ) := by
  have h₀ := (firstGoodSlice M y).ir 0
  have hq : (y : ℝ) * ((M.alloc (x, y)).2 : ℝ) ≤ y :=
    mul_le_of_le_one_right y.coe_nonneg (M.alloc (x, y)).2.2.2
  simp only [scalarValue, NNReal.coe_zero, zero_mul, zero_sub] at h₀
  change M.payment (x, y) ≤ M.payment (x, y) - (y : ℝ) * ((M.alloc (x, y)).2 : ℝ) -
    (firstGoodSlice M y).payment 0 + (y : ℝ)
  linarith

private theorem firstGood_tail_le (M : MeasurableSellingMechanism twoGoodValue) (μ : Measure ℝ≥0)
    (y : ℝ≥0) :
    (∫⁻ x, (Ici y).indicator (fun x => ENNReal.ofReal (M.payment (x, y))) x ∂μ) ≤
      MeasurableSellingMechanism.optimalRevenue scalarValue μ + postedRevenue μ y := by
  let N := (firstGoodSlice M y).normalize 0 scalarValue_nonneg
  have hn (x : ℝ≥0) : 0 ≤ N.payment x := by
    apply sub_nonneg.mpr
    exact (firstGoodSlice M y).payment_le_of_zeroValue 0 (by simp [scalarValue]) x
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (N.payment x) + (Ici y).indicator (fun _ => (y : ℝ≥0∞)) x ∂μ := by
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ Ici y
      · rw [indicator_of_mem hx, indicator_of_mem hx, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_add (hn x) y.coe_nonneg]
        exact ENNReal.ofReal_le_ofReal (payment_le_slice_add M x y)
      · simp [indicator_of_notMem hx]
    _ = N.positiveRevenue μ + postedRevenue μ y := by
      rw [lintegral_add_left N.measurable_payment.ennreal_ofReal,
        lintegral_indicator_const measurableSet_Ici]
      rfl
    _ ≤ _ := by
      refine add_le_add ?_ le_rfl
      exact le_iSup (fun Q : MeasurableSellingMechanism scalarValue => Q.positiveRevenue μ) N

private noncomputable def firstRegion (M : MeasurableSellingMechanism twoGoodValue)
    (z : ℝ≥0 × ℝ≥0) : ℝ≥0∞ :=
  if z.2 ≤ z.1 then ENNReal.ofReal (M.payment z) else 0

private theorem measurable_firstRegion (M : MeasurableSellingMechanism twoGoodValue) :
    Measurable (firstRegion M) :=
  M.measurable_payment.ennreal_ofReal.indicator (measurableSet_le measurable_snd measurable_fst)

private theorem firstRegion_le (M : MeasurableSellingMechanism twoGoodValue) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure μ] (y : ℝ≥0) :
    (∫⁻ x, firstRegion M (x, y) ∂μ) ≤ monopolyRevenue μ + monopolyRevenue μ := by
  have h := firstGood_tail_le M μ y
  rw [scalar_optimalRevenue_eq_monopolyRevenue] at h
  exact h.trans (add_le_add le_rfl (le_iSup (postedRevenue μ) y))

/-- For probability laws `μ` and `ν` on `ℝ≥0`, the positive-part revenue of every measurable
two-good mechanism under `μ.prod ν` is at most `2 * (monopolyRevenue μ + monopolyRevenue ν)`. -/
theorem positiveRevenue_prod_le (M : MeasurableSellingMechanism twoGoodValue) (μ ν : Measure ℝ≥0)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    M.positiveRevenue (μ.prod ν) ≤ 2 * (monopolyRevenue μ + monopolyRevenue ν) := by
  let f := firstRegion M
  let g := fun z : ℝ≥0 × ℝ≥0 => firstRegion (swapGoods M) z.swap
  have hf : Measurable f := measurable_firstRegion M
  have hg : Measurable g := (measurable_firstRegion (swapGoods M)).comp measurable_swap
  have h₁ : (∫⁻ z, f z ∂μ.prod ν) ≤ monopolyRevenue μ + monopolyRevenue μ := by
    rw [lintegral_prod_symm f hf.aemeasurable]
    calc
      _ ≤ ∫⁻ _, (monopolyRevenue μ + monopolyRevenue μ) ∂ν :=
        lintegral_mono fun y => firstRegion_le M μ y
      _ = _ := by simp
  have h₂ : (∫⁻ z, g z ∂μ.prod ν) ≤ monopolyRevenue ν + monopolyRevenue ν := by
    rw [lintegral_prod g hg.aemeasurable]
    calc
      _ ≤ ∫⁻ _, (monopolyRevenue ν + monopolyRevenue ν) ∂μ :=
        lintegral_mono fun x => firstRegion_le (swapGoods M) ν x
      _ = _ := by simp
  calc
    _ ≤ ∫⁻ z, f z + g z ∂μ.prod ν := by
      refine lintegral_mono fun z => ?_
      rcases le_total z.2 z.1 with h | h
      · exact le_add_of_le_left (by simp [f, firstRegion, h])
      · exact le_add_of_le_right (by simp [g, firstRegion, swapGoods, h])
    _ = (∫⁻ z, f z ∂μ.prod ν) + ∫⁻ z, g z ∂μ.prod ν := lintegral_add_left hf g
    _ ≤ (monopolyRevenue μ + monopolyRevenue μ) + (monopolyRevenue ν + monopolyRevenue ν) :=
      add_le_add h₁ h₂
    _ = _ := by rw [two_mul, add_add_add_comm]

/-- For probability laws `μ` and `ν` on `ℝ≥0`, the optimal two-good revenue under `μ.prod ν`
is at most `2 * (monopolyRevenue μ + monopolyRevenue ν)`: the monopoly-price form of
`optimalRevenue_prod_le_two_mul_add_optimalRevenue`. -/
theorem optimalRevenue_prod_le (μ ν : Measure ℝ≥0) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    MeasurableSellingMechanism.optimalRevenue twoGoodValue (μ.prod ν) ≤
      2 * (monopolyRevenue μ + monopolyRevenue ν) :=
  iSup_le fun M => positiveRevenue_prod_le M μ ν

/-- **Hart–Nisan, Theorem 1.** For probability laws `μ` and `ν` on `ℝ≥0`, the optimal revenue
from one additive buyer with values distributed as `μ.prod ν` is at most twice the sum of the
optimal one-good revenues under `μ` and `ν`. Optima are over measurable direct mechanisms
(`MeasurableSellingMechanism`). -/
theorem optimalRevenue_prod_le_two_mul_add_optimalRevenue (μ ν : Measure ℝ≥0)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurableSellingMechanism.optimalRevenue twoGoodValue (μ.prod ν) ≤
      2 * (MeasurableSellingMechanism.optimalRevenue scalarValue μ +
        MeasurableSellingMechanism.optimalRevenue scalarValue ν) := by
  rw [scalar_optimalRevenue_eq_monopolyRevenue, scalar_optimalRevenue_eq_monopolyRevenue]
  exact optimalRevenue_prod_le μ ν

/-- The mechanism that posts one price per item and allows the buyer to take either, both,
or neither. Each item is bought at equality. -/
noncomputable def separatePrices (s t : ℝ≥0) : MeasurableSellingMechanism twoGoodValue where
  alloc z := ((postedPrice s).alloc z.1, (postedPrice t).alloc z.2)
  payment z := (postedPrice s).payment z.1 + (postedPrice t).payment z.2
  measurable_alloc := ((postedPrice s).measurable_alloc.comp measurable_fst).prodMk
    ((postedPrice t).measurable_alloc.comp measurable_snd)
  measurable_payment := ((postedPrice s).measurable_payment.comp measurable_fst).add
    ((postedPrice t).measurable_payment.comp measurable_snd)
  dsic x r := by
    have h₁ := (postedPrice s).dsic x.1 r.1
    have h₂ := (postedPrice t).dsic x.2 r.2
    simp only [scalarValue] at h₁ h₂
    simp only [twoGoodValue]
    linarith
  ir x := by
    have h₁ := (postedPrice s).ir x.1
    have h₂ := (postedPrice t).ir x.2
    simp only [scalarValue] at h₁ h₂
    simp only [twoGoodValue]
    linarith

/-- For probability laws `μ` and `ν` on `ℝ≥0`, the mechanism with prices `s` and `t` earns
`postedRevenue μ s + postedRevenue ν t` under `μ.prod ν`. -/
theorem separatePrices_positiveRevenue (μ ν : Measure ℝ≥0) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (s t : ℝ≥0) :
    (separatePrices s t).positiveRevenue (μ.prod ν) = postedRevenue μ s + postedRevenue ν t := by
  let f := fun x => ENNReal.ofReal ((postedPrice s).payment x)
  let g := fun y => ENNReal.ofReal ((postedPrice t).payment y)
  have hs (x : ℝ≥0) : 0 ≤ (postedPrice s).payment x := by
    by_cases hx : s ≤ x <;> simp [postedPrice, hx]
  have ht (y : ℝ≥0) : 0 ≤ (postedPrice t).payment y := by
    by_cases hy : t ≤ y <;> simp [postedPrice, hy]
  have hf : Measurable f := (postedPrice s).measurable_payment.ennreal_ofReal
  have hg : Measurable g := (postedPrice t).measurable_payment.ennreal_ofReal
  simp only [MeasurableSellingMechanism.positiveRevenue, separatePrices,
    ENNReal.ofReal_add (hs _) (ht _)]
  change (∫⁻ z, f z.1 + g z.2 ∂μ.prod ν) = _
  have hf' : Measurable (fun z : ℝ≥0 × ℝ≥0 => f z.1) := hf.comp measurable_fst
  have hg' : Measurable (fun z : ℝ≥0 × ℝ≥0 => g z.2) := hg.comp measurable_snd
  rw [lintegral_add_left hf', lintegral_prod _ hf'.aemeasurable,
    lintegral_prod_symm _ hg'.aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]
  exact congrArg₂ (· + ·) (postedPrice_positiveRevenue μ s) (postedPrice_positiveRevenue ν t)

/-- Separate revenue: the supremum, over pairs of prices, of the positive-part revenue of
`separatePrices` under `μ.prod ν`. -/
noncomputable def separateRevenue (μ ν : Measure ℝ≥0) : ℝ≥0∞ :=
  ⨆ p : ℝ≥0 × ℝ≥0, (separatePrices p.1 p.2).positiveRevenue (μ.prod ν)

/-- For probability laws `μ` and `ν` on `ℝ≥0`, `separateRevenue μ ν` is
`monopolyRevenue μ + monopolyRevenue ν`. -/
theorem separateRevenue_eq_add (μ ν : Measure ℝ≥0) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : separateRevenue μ ν = monopolyRevenue μ + monopolyRevenue ν := by
  simp only [separateRevenue, separatePrices_positiveRevenue]
  have h₁ : (⨆ p : ℝ≥0 × ℝ≥0, postedRevenue μ p.1) = monopolyRevenue μ := by
    refine le_antisymm (iSup_le fun p => le_iSup (postedRevenue μ) p.1) ?_
    exact iSup_le fun t => le_iSup (fun p : ℝ≥0 × ℝ≥0 => postedRevenue μ p.1) (t, 0)
  have h₂ : (⨆ p : ℝ≥0 × ℝ≥0, postedRevenue ν p.2) = monopolyRevenue ν := by
    refine le_antisymm (iSup_le fun p => le_iSup (postedRevenue ν) p.2) ?_
    exact iSup_le fun t => le_iSup (fun p : ℝ≥0 × ℝ≥0 => postedRevenue ν p.2) (0, t)
  rw [← h₁, ← h₂]
  symm
  exact ENNReal.iSup_add_iSup (fun p q => ⟨(p.1, q.2), le_rfl⟩)

/-- **Hart–Nisan inequality.** For probability laws `μ` and `ν` on `ℝ≥0`, the optimal two-good
revenue under `μ.prod ν` is at most twice the separate revenue. -/
theorem optimalRevenue_prod_le_two_separateRevenue (μ ν : Measure ℝ≥0)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurableSellingMechanism.optimalRevenue twoGoodValue (μ.prod ν) ≤
      2 * separateRevenue μ ν := by
  rw [separateRevenue_eq_add]
  exact optimalRevenue_prod_le μ ν

/-- For any measures `μ` and `ν` on `ℝ≥0`, separate revenue is at most the optimal two-good
revenue under `μ.prod ν`. -/
theorem separateRevenue_le_optimalRevenue (μ ν : Measure ℝ≥0) :
    separateRevenue μ ν ≤ MeasurableSellingMechanism.optimalRevenue twoGoodValue (μ.prod ν) :=
  iSup_le fun p => le_iSup
    (fun M : MeasurableSellingMechanism twoGoodValue => M.positiveRevenue (μ.prod ν))
    (separatePrices p.1 p.2)

/-- For probability laws `μ` and `ν` on `ℝ≥0`, the supremum of signed expected revenues of
measurable two-good mechanisms under `μ.prod ν` is at most twice the separate revenue. -/
theorem iSup_expectedRevenue_prod_le_two_separateRevenue (μ ν : Measure ℝ≥0)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (⨆ M : MeasurableSellingMechanism twoGoodValue, M.expectedRevenue (μ.prod ν)) ≤
      ((2 * separateRevenue μ ν : ℝ≥0∞) : EReal) := by
  let a₀ : AllocationProbability := ⟨0, by simp⟩
  rw [← MeasurableSellingMechanism.coe_optimalRevenue (value := twoGoodValue) (μ.prod ν) (0, 0)
    (by simp [twoGoodValue]) (fun x a => add_nonneg
      (mul_nonneg x.1.coe_nonneg a.1.2.1) (mul_nonneg x.2.coe_nonneg a.2.2.1)) (a₀, a₀),
    EReal.coe_ennreal_le_coe_ennreal_iff]
  exact optimalRevenue_prod_le_two_separateRevenue μ ν

end MathlibExt.GameTheory.MechanismDesign
