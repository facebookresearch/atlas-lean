/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.UniformTwoRevenueRatio
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

open MeasureTheory Set MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-! Tests for the posted-price versus reserve comparison with two uniform buyers. -/

/-- The no-reserve revenue in the strict order is the expected Vickrey price. -/
example : (∫ b, reserveReceipt 0 b ∂Measure.pi fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) =
    ∫ b, vickreyPrice b ∂Measure.pi fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1) := by
  rw [show (∫ b, reserveReceipt 0 b ∂Measure.pi fun _ : Fin 2 =>
      volume.restrict (Icc (0 : ℝ) 1)) = 1 / 3 from uniformTwoReserveRevenue_zero,
    integral_vickreyPrice_uniformTwo]

/-- For two independent uniform buyers, reserve `0` earns less than reserve `1 / 2`, by way
of the best common price. -/
example : (∫ b, reserveReceipt 0 b ∂Measure.pi fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) <
    ∫ b, reserveReceipt (1 / 2) b ∂Measure.pi fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1) :=
  uniformTwo_noReserve_lt_bestPrice.trans uniformTwo_bestPrice_lt_bestReserve

/-- The two ratios are reciprocal, and the reserve-over-price ratio exceeds `1`. -/
example : (5 * √3 / 8) * (8 / (5 * √3)) = (1 : ℝ) ∧ (1 : ℝ) < 5 * √3 / 8 := by
  have hs : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨by field_simp, ?_⟩
  rw [lt_div_iff₀ (by norm_num)]
  nlinarith

/-- Using the best common price as a reserve does not attain the best reserve revenue. -/
example : (∫ b, reserveReceipt (1 / √3) b ∂Measure.pi
    fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) < 5 / 12 := by
  refine lt_of_le_of_ne (uniformTwoReserveRevenue_le _) fun h => ?_
  have h2 := (uniformTwoReserveRevenue_eq_max_iff _).mp h
  have hs : √3 ≠ 0 := by positivity
  have h3 : √3 = 2 := by
    field_simp at h2
    linarith
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [h3] at this
  norm_num at this

/-- The best reserve beats every nonnegative common price. -/
example (p : ℝ) (hp : 0 ≤ p) :
    (∫ v, anonymousReceipt p v ∂Measure.pi fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) <
      ∫ b, reserveReceipt (1 / 2) b ∂Measure.pi
        fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1) :=
  (uniformTwo_anonymousRevenue_isGreatest.2 ⟨p, hp, rfl⟩).trans_lt
    (uniformTwo_anonymousRevenue_at_optimal_price ▸ uniformTwo_bestPrice_lt_bestReserve)

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.uniformTwo_sSup_reserve_div_sSup_price' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniformTwo_sSup_reserve_div_sSup_price

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.uniformTwo_sSup_price_div_sSup_reserve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniformTwo_sSup_price_div_sSup_reserve

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.uniformTwo_bestPrice_lt_bestReserve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniformTwo_bestPrice_lt_bestReserve

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.uniformTwo_noReserve_lt_bestPrice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniformTwo_noReserve_lt_bestPrice
