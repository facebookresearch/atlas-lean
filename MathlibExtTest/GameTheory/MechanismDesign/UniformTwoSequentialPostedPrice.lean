/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.UniformTwoSequentialPostedPrice
import MathlibExt.GameTheory.MechanismDesign.AnonymousReserveBenchmarkBridge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Clients: sequential posted prices versus the anonymous reserve for two uniform buyers

* The two benchmarks are `25 / 64` and `5 / 12`, and the anonymous reserve is strictly better;
  with the capped equal-revenue instance the order reverses, so neither benchmark dominates.
* The reversed order with swapped prices `(1 / 2, 5 / 8)` also earns `25 / 64`, whereas the index
  order with the same swapped prices earns only `47 / 128`.
* A first price above the support is never accepted: `(3 / 2, 1 / 2)` earns `1 / 4`, the second
  buyer's monopoly revenue.
* Wrong constants are refuted: the sequential benchmark is not `5 / 12`, and `5 / 12` is not the
  revenue of any sequential posted price with nonnegative prices.
* The real anonymous-reserve benchmark of the product law is also `5 / 12`, through the bridge.
* The uniform law on `[0, 1]` matters: for two buyers with independent values uniform on `[1, 2]`,
  the offers `(5 / 8, 1 / 2)` earn `5 / 8`, not `25 / 64` (the first offer is always accepted), and
  the common price `1` earns `1`, so the sequential posted-price benchmark of those laws is at
  least `1`.
-/

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

namespace MathlibExtTest.GameTheory.MechanismDesign.UniformTwoSequentialPostedPrice

local notation "νU" => fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)

private instance : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Icc]⟩

/-! ### The benchmarks -/

example : sequentialPostedPriceBenchmark νU = ENNReal.ofReal (25 / 64) ∧
    anonymousReserveBenchmark νU = ENNReal.ofReal (5 / 12) ∧
    sequentialPostedPriceBenchmark νU < anonymousReserveBenchmark νU :=
  ⟨uniformTwo_sequentialPostedPriceBenchmark, uniformTwo_anonymousReserveBenchmark,
    uniformTwo_sequentialPostedPriceBenchmark_lt_anonymousReserveBenchmark⟩

/-- The reserve `1 / 2` is the actual auction behind `5 / 12`: its expected receipt. -/
example : ∫ b, reserveReceipt (1 / 2) b ∂Measure.pi νU = 5 / 12 := uniformTwoReserveRevenue_half

/-- The real anonymous-reserve benchmark of the product law is `5 / 12` as well. -/
example : PersonalizedReserve.anonymousReserveBenchmark (Measure.pi νU) = 5 / 12 := by
  rw [PersonalizedReserve.anonymousReserveBenchmark_pi_eq_toReal,
    uniformTwo_anonymousReserveBenchmark, ENNReal.toReal_ofReal (by norm_num)]

/-- Neither benchmark dominates the other. -/
example : ¬ (∀ μ : Fin 2 → Measure ℝ, (∀ i, IsProbabilityMeasure (μ i)) →
      sequentialPostedPriceBenchmark μ ≤ anonymousReserveBenchmark μ) ∧
    ¬ (∀ μ : Fin 2 → Measure ℝ, (∀ i, IsProbabilityMeasure (μ i)) →
      anonymousReserveBenchmark μ ≤ sequentialPostedPriceBenchmark μ) := by
  obtain ⟨⟨μ₁, h₁, lt₁⟩, ⟨μ₂, h₂, lt₂⟩⟩ :=
    sequentialPostedPriceBenchmark_anonymousReserveBenchmark_incomparable
  exact ⟨fun h => (h μ₂ h₂).not_gt lt₂, fun h => (h μ₁ h₁).not_gt lt₁⟩

/-! ### Orders, swapped prices and prices above the support -/

-- At a zero first price, a tie already sells. Even when both buyers would accept their own
-- prices, the second buyer cannot be the first acceptor.
example : IsFirstAcceptor 1 (![0, 0] : Fin 2 → ℝ) ![0, 1] 0 ∧
    ¬ IsFirstAcceptor 1 (![0, 0] : Fin 2 → ℝ) ![0, 1] 1 := by
  have hfirst : IsFirstAcceptor 1 (![0, 0] : Fin 2 → ℝ) ![0, 1] 0 := by
    rw [isFirstAcceptor_one_iff]
    exact ⟨by norm_num, fun j hj => (Fin.not_lt_zero j hj).elim⟩
  exact ⟨hfirst, fun hsecond => (by decide : (0 : Fin 2) ≠ 1) (hfirst.unique hsecond)⟩


/-- Revenue in index order from the product formula, at prices in `[0, 1]`. -/
private theorem revenue_index_order {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    sequentialPostedPriceRevenue νU 1 ![a, b] = a * (1 - a) + b * ((1 - b) * a) := by
  rw [sequentialPostedPriceRevenue_eq, Fin.sum_univ_two]
  have h0 : Finset.univ.filter (fun k : Fin 2 => (1 : Equiv.Perm (Fin 2)).symm k <
      (1 : Equiv.Perm (Fin 2)).symm 0) = ∅ := by decide
  have h1 : Finset.univ.filter (fun k : Fin 2 => (1 : Equiv.Perm (Fin 2)).symm k <
      (1 : Equiv.Perm (Fin 2)).symm 1) = {0} := by decide
  rw [h0, h1, Finset.prod_empty, Finset.prod_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, uniformIcc_real_Ici,
    uniformIcc_real_Iio, min_eq_left ha.2, max_eq_right ha.1, min_eq_left hb.2,
    max_eq_right hb.1, mul_one]

/-- **Reversed order, swapped prices.** Offering buyer `1` first at `5 / 8` and then buyer `0` at
`1 / 2` also earns `25 / 64`. -/
example : sequentialPostedPriceRevenue νU (Equiv.swap 0 1) ![1 / 2, 5 / 8] = 25 / 64 := by
  rw [sequentialPostedPriceRevenue_eq, Fin.sum_univ_two]
  have h0 : Finset.univ.filter (fun k : Fin 2 => (Equiv.swap (0 : Fin 2) 1).symm k <
      (Equiv.swap (0 : Fin 2) 1).symm 0) = {1} := by decide
  have h1 : Finset.univ.filter (fun k : Fin 2 => (Equiv.swap (0 : Fin 2) 1).symm k <
      (Equiv.swap (0 : Fin 2) 1).symm 1) = ∅ := by decide
  rw [h0, h1, Finset.prod_empty, Finset.prod_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, uniformIcc_real_Ici,
    uniformIcc_real_Iio]
  norm_num

/-- **Index order, swapped prices.** Offering buyer `0` first at `1 / 2` and then buyer `1` at
`5 / 8` earns `47 / 128 < 25 / 64`: the order matters. -/
example : sequentialPostedPriceRevenue νU 1 ![1 / 2, 5 / 8] = 47 / 128 ∧
    (47 / 128 : ℝ) < 25 / 64 := by
  rw [revenue_index_order (by norm_num) (by norm_num)]
  norm_num

/-- **A price above the support.** The first price `3 / 2` is never accepted, so `(3 / 2, 1 / 2)`
earns `1 / 4`, the revenue of offering `1 / 2` to the second buyer alone. -/
example : sequentialPostedPriceRevenue νU 1 ![3 / 2, 1 / 2] = 1 / 4 := by
  rw [sequentialPostedPriceRevenue_eq, Fin.sum_univ_two]
  have h0 : Finset.univ.filter (fun k : Fin 2 => (1 : Equiv.Perm (Fin 2)).symm k <
      (1 : Equiv.Perm (Fin 2)).symm 0) = ∅ := by decide
  have h1 : Finset.univ.filter (fun k : Fin 2 => (1 : Equiv.Perm (Fin 2)).symm k <
      (1 : Equiv.Perm (Fin 2)).symm 1) = {0} := by decide
  rw [h0, h1, Finset.prod_empty, Finset.prod_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, uniformIcc_real_Ici,
    uniformIcc_real_Iio]
  norm_num

/-- The same maximizing offers in the characterization: `(5 / 8, 1 / 2)` attains `25 / 64`, and
`(3 / 5, 1 / 2)` does not. -/
example : sequentialPostedPriceRevenue νU 1 ![5 / 8, 1 / 2] = 25 / 64 ∧
    sequentialPostedPriceRevenue νU 1 ![3 / 5, 1 / 2] ≠ 25 / 64 := by
  refine ⟨uniformTwo_sequentialPostedPriceRevenue_offers, fun h => ?_⟩
  have hp : ∀ i, 0 ≤ (![3 / 5, 1 / 2] : Fin 2 → ℝ) i := fun i => by fin_cases i <;> norm_num
  have := ((uniformTwo_sequentialPostedPriceRevenue_eq_iff hp).mp h).1
  norm_num at this

/-! ### Wrong constants -/

/-- The sequential benchmark is not the anonymous reserve value `5 / 12`. -/
example : sequentialPostedPriceBenchmark νU ≠ ENNReal.ofReal (5 / 12) := by
  rw [uniformTwo_sequentialPostedPriceBenchmark]
  intro h
  have := (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).mp h
  norm_num at this

/-- No order and no nonnegative price vector earns `5 / 12`. -/
example (σ : Equiv.Perm (Fin 2)) (p : Fin 2 → ℝ) (hp : ∀ i, 0 ≤ p i) :
    sequentialPostedPriceRevenue νU σ p ≠ 5 / 12 := by
  intro h
  have := uniformTwo_sequentialPostedPriceRevenue_le σ hp
  rw [h] at this
  norm_num at this

/-! ### A different law: two independent buyers uniform on `[1, 2]` -/

local notation "νS" => fun _ : Fin 2 => volume.restrict (Icc (1 : ℝ) 2)

private instance : IsProbabilityMeasure (volume.restrict (Icc (1 : ℝ) 2)) :=
  ⟨by simp [Real.volume_Icc]; norm_num⟩

private theorem shifted_real_Ici {p : ℝ} (hp : p ≤ 1) :
    (volume.restrict (Icc (1 : ℝ) 2)).real (Ici p) = 1 := by
  rw [measureReal_restrict_apply measurableSet_Ici,
    inter_eq_right.mpr (fun x (hx : x ∈ Icc (1 : ℝ) 2) => le_trans hp hx.1),
    Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

private theorem shifted_real_Iio {p : ℝ} (hp : p ≤ 1) :
    (volume.restrict (Icc (1 : ℝ) 2)).real (Iio p) = 0 := by
  rw [measureReal_restrict_apply measurableSet_Iio]
  have : Iio p ∩ Icc (1 : ℝ) 2 = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    linarith
  rw [this, measureReal_empty]

/-- With values uniform on `[1, 2]` the first offer `5 / 8` is always accepted, so the offers
`(5 / 8, 1 / 2)` earn `5 / 8`, not `25 / 64`. -/
example : sequentialPostedPriceRevenue νS 1 ![5 / 8, 1 / 2] = 5 / 8 := by
  rw [sequentialPostedPriceRevenue_eq, Fin.sum_univ_two]
  have h0 : Finset.univ.filter (fun k : Fin 2 => (1 : Equiv.Perm (Fin 2)).symm k <
      (1 : Equiv.Perm (Fin 2)).symm 0) = ∅ := by decide
  have h1 : Finset.univ.filter (fun k : Fin 2 => (1 : Equiv.Perm (Fin 2)).symm k <
      (1 : Equiv.Perm (Fin 2)).symm 1) = {0} := by decide
  rw [h0, h1, Finset.prod_empty, Finset.prod_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [shifted_real_Ici (by norm_num), shifted_real_Ici (by norm_num),
    shifted_real_Iio (by norm_num)]
  norm_num

/-- With values uniform on `[1, 2]` the common price `1` earns `1`, so the sequential posted-price
benchmark of these laws is at least `1`, above `25 / 64`. -/
example : sequentialPostedPriceRevenue νS 1 (fun _ => 1) = 1 ∧
    ENNReal.ofReal 1 ≤ sequentialPostedPriceBenchmark νS ∧
    sequentialPostedPriceBenchmark νS ≠ ENNReal.ofReal (25 / 64) := by
  have hrev : sequentialPostedPriceRevenue νS 1 (fun _ => 1) = 1 := by
    rw [sequentialPostedPriceRevenue_const_eq, Fin.prod_univ_two, shifted_real_Iio le_rfl]
    norm_num
  have hb : ENNReal.ofReal 1 ≤ sequentialPostedPriceBenchmark νS := by
    have h := (ofReal_sequentialPostedPriceRevenue_le_benchmarkAt νS 1 fun _ => zero_le_one).trans
      (sequentialPostedPriceBenchmarkAt_le νS 1)
    rwa [hrev] at h
  refine ⟨hrev, hb, fun h => ?_⟩
  rw [h, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hb
  norm_num at hb

/-! ### Axiom guards -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.uniformTwo_sequentialPostedPriceRevenue_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniformTwo_sequentialPostedPriceRevenue_le

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.uniformTwo_sequentialPostedPriceRevenue_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniformTwo_sequentialPostedPriceRevenue_eq_iff

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.uniformTwo_sequentialPostedPriceBenchmark' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniformTwo_sequentialPostedPriceBenchmark

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.uniformTwo_anonymousReserveBenchmark' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniformTwo_anonymousReserveBenchmark

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.uniformTwo_sequentialPostedPriceBenchmark_lt_anonymousReserveBenchmark' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniformTwo_sequentialPostedPriceBenchmark_lt_anonymousReserveBenchmark

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.sequentialPostedPriceBenchmark_anonymousReserveBenchmark_incomparable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sequentialPostedPriceBenchmark_anonymousReserveBenchmark_incomparable

end MathlibExtTest.GameTheory.MechanismDesign.UniformTwoSequentialPostedPrice
