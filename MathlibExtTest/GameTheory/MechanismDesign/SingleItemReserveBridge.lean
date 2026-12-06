/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SingleItemReserveBridge

open MeasureTheory Set Function
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction
open MathlibExt.GameTheory.MechanismDesign.SingleItemReserveAuction
open MathlibExt.GameTheory.MechanismDesign.SingleItemReserveBridge

/-! ## Boundary: one bidder whose bid equals the reserve

The at-least-`r` auction sells at the price `1/2`; the strictly-above-`r` auction withholds. -/

example : SingleItemPricing.reserveAllocation (1 / 2) (![1 / 2] : Fin 1 → ℝ) 0 = 1 ∧
    SingleItemPricing.reservePayment (1 / 2) (![1 / 2] : Fin 1 → ℝ) 0 = 1 / 2 ∧
    reserveAlloc (1 / 2) (![1 / 2] : Fin 1 → ℝ) 0 = 0 ∧
    reservePay (1 / 2) (![1 / 2] : Fin 1 → ℝ) 0 = 0 := by
  have hw : vickreyWinner (![1 / 2] : Fin 1 → ℝ) = 0 := Subsingleton.elim _ _
  have hb : (![1 / 2] : Fin 1 → ℝ) (vickreyWinner (![1 / 2] : Fin 1 → ℝ)) = 1 / 2 := by
    rw [hw]; rfl
  have hprice : vickreyPrice (![1 / 2] : Fin 1 → ℝ) = 0 := by
    apply QuasilinearMechanism.vickreyPrice_eq_zero_of_forall_eq_zero
    intro j hj
    exact absurd (Subsingleton.elim j _) hj
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [reserveAllocation_of_winner_eq hb, hw, Pi.single_eq_same]
  · unfold SingleItemPricing.reservePayment
    rw [ite_eq_left hb.ge, hw, Pi.single_eq_same, hprice]
    norm_num
  · rw [reserveAlloc_of_winner_eq hb, Pi.zero_apply]
  · rw [reservePay_eq_reservePrice_mul (by norm_num) _ 0 (by norm_num),
      reserveAlloc_of_winner_eq hb, Pi.zero_apply, mul_zero]

/-! ## Boundary: two bidders, the highest bid equals the reserve -/

example : SingleItemPricing.reserveAllocation (1 / 2) (![1 / 2, 2 / 5] : Fin 2 → ℝ) =
      Pi.single 0 1 ∧
    SingleItemPricing.reservePayment (1 / 2) (![1 / 2, 2 / 5] : Fin 2 → ℝ) = Pi.single 0 (1 / 2) ∧
    reserveAlloc (1 / 2) (![1 / 2, 2 / 5] : Fin 2 → ℝ) = 0 ∧
    reservePay (1 / 2) (![1 / 2, 2 / 5] : Fin 2 → ℝ) = 0 := by
  have hw : vickreyWinner (![1 / 2, 2 / 5] : Fin 2 → ℝ) = 0 := by
    rw [vickreyWinner_eq_iff]
    exact ⟨fun j => by fin_cases j <;> norm_num, fun j hj => absurd hj (Fin.not_lt_zero j)⟩
  have hb : (![1 / 2, 2 / 5] : Fin 2 → ℝ) (vickreyWinner (![1 / 2, 2 / 5] : Fin 2 → ℝ)) =
      1 / 2 := by
    rw [hw]; rfl
  refine ⟨(reserveAllocation_of_winner_eq hb).trans (by rw [hw]),
    (reservePayment_of_winner_eq (by norm_num) hb).trans (by rw [hw]),
    reserveAlloc_of_winner_eq hb,
    reservePay_of_winner_eq (by norm_num) (fun j => by fin_cases j <;> norm_num) hb⟩

/-! ## Off the boundary the two auctions agree -/

example : reservePay (1 / 2) (![4 / 5, 3 / 5] : Fin 2 → ℝ) =
    SingleItemPricing.reservePayment (1 / 2) (![4 / 5, 3 / 5] : Fin 2 → ℝ) := by
  have hw : vickreyWinner (![4 / 5, 3 / 5] : Fin 2 → ℝ) = 0 := by
    rw [vickreyWinner_eq_iff]
    exact ⟨fun j => by fin_cases j <;> norm_num, fun j hj => absurd hj (Fin.not_lt_zero j)⟩
  refine reservePay_eq_reservePayment (by norm_num) (fun j => by fin_cases j <;> norm_num) ?_
  rw [hw]
  norm_num

/-! ## In expectation: uniform values on `[0, 1]`, every positive number of bidders -/

example (n : ℕ) [Nonempty (Fin n)] (r : ℝ) (hr : 0 ≤ r) :
    ∫ b, ∑ i, reservePay r b i
        ∂(Measure.pi (valueLaw (fun _ : Fin n => fun _ => (1 : ℝ)) (fun _ => 0) (fun _ => 1))) =
      ∫ b, ∑ i, SingleItemPricing.reservePayment r b i
        ∂(Measure.pi (valueLaw (fun _ : Fin n => fun _ => (1 : ℝ)) (fun _ => 0) (fun _ => 1))) :=
  integral_sum_reservePay_eq_reservePayment (fun _ => one_pos) (fun _ => continuousOn_const)
    (fun _ _ _ => one_pos) (fun _ => by simp) hr

/-! ## In expectation: bidders with different uniform laws

Bidder `0` is uniform on `[0, 1]` and bidder `1` uniform on `[0, 2]`; for every nonnegative
reserve the two auctions raise the same expected revenue. -/

example (r : ℝ) (hr : 0 ≤ r) :
    ∫ b, ∑ i, reservePay r b i ∂(Measure.pi
        (valueLaw (fun i _ => 1 / (![1, 2] : Fin 2 → ℝ) i) (fun _ => 0) ![1, 2])) =
      ∫ b, ∑ i, SingleItemPricing.reservePayment r b i ∂(Measure.pi
        (valueLaw (fun i _ => 1 / (![1, 2] : Fin 2 → ℝ) i) (fun _ => 0) ![1, 2])) := by
  have hpos : ∀ i, 0 < (![1, 2] : Fin 2 → ℝ) i := fun i => by fin_cases i <;> norm_num
  exact integral_sum_reservePay_eq_reservePayment hpos (fun _ => continuousOn_const)
    (fun i _ _ => one_div_pos.2 (hpos i))
    (fun i => by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        mul_one_div_cancel (hpos i).ne'])
    hr

/-! ## Admissibility of the at-least-`r` auction

For bidders with different uniform laws and the reserve `1 / 2`, and for uniform values on
`[0, 1]` with any number of bidders and the reserve `0`, the at-least-`r` auction belongs to
the benchmark class. -/

example : IsFeasibleBICIR (fun i _ => 1 / (![1, 2] : Fin 2 → ℝ) i) ![1, 2]
    (SingleItemPricing.reserveAllocation (1 / 2)) (SingleItemPricing.reservePayment (1 / 2)) := by
  have hpos : ∀ i, 0 < (![1, 2] : Fin 2 → ℝ) i := fun i => by fin_cases i <;> norm_num
  exact isFeasibleBICIR_reservePayment hpos (fun _ => continuousOn_const)
    (fun i _ _ => one_div_pos.2 (hpos i))
    (fun i => by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        mul_one_div_cancel (hpos i).ne'])
    (by norm_num)

example (n : ℕ) [Nonempty (Fin n)] :
    IsFeasibleBICIR (fun _ : Fin n => fun _ => (1 : ℝ)) (fun _ => 1)
      (SingleItemPricing.reserveAllocation 0) (SingleItemPricing.reservePayment 0) :=
  isFeasibleBICIR_reservePayment (fun _ => one_pos) (fun _ => continuousOn_const)
    (fun _ _ _ => one_pos) (fun _ => by simp) le_rfl
