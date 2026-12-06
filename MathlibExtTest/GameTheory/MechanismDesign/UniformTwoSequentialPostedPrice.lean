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
