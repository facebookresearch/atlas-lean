/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PersonalizedReserveBenchmark
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # Cross-checks for the reserve benchmarks

The bridge to `reserveReceipt` is checked on a concrete profile, and for two independent
`U[0, 1]` bidders the anonymous-reserve benchmark is computed from the independently derived
reserve-revenue curve: it is `5 / 12`, and it bounds every posted price and is bounded by the
personalized benchmark.
-/

open MathlibExt.GameTheory.MechanismDesign MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MeasureTheory Set

/-- The two receipt definitions agree on the profile `(5, 4)` with reserve `2`: both are `4`. -/
example : reserveReceipt 2 (![5, 4] : Fin 2 → ℝ) = 4 ∧
    ∑ i, (anonymousReserve 2 2).pay ![5, 4] i = reserveReceipt 2 ![5, 4] := by
  refine ⟨?_, sum_anonymousReserve_pay_eq_reserveReceipt (by norm_num) _⟩
  rw [reserveReceipt_finTwo]
  norm_num

/-- The joint reserve and top-bid tie goes to the least index; the other buyer is not charged. -/
example : (anonymousReserve 2 1).alloc ![1, 1] = ![1, 0] ∧
    (anonymousReserve 2 1).pay ![1, 1] = ![1, 0] := by
  rw [anonymousReserve_alloc_eq_reserveAllocation (by norm_num),
    anonymousReserve_pay_eq_reservePayment (by norm_num)]
  have hw : vickreyWinner (![1, 1] : Fin 2 → ℝ) = 0 := by rw [vickreyWinner_finTwo]; norm_num
  have hp : vickreyPrice (![1, 1] : Fin 2 → ℝ) = 1 := by rw [vickreyPrice_finTwo]; norm_num
  constructor <;> ext i <;> fin_cases i <;> norm_num [reserveAllocation, reservePayment, hw, hp]

/-- A lone qualifying bid equal to the reserve wins even when it is not the least index. -/
example : (anonymousReserve 2 2).alloc ![0, 2] = ![0, 1] ∧
    (anonymousReserve 2 2).pay ![0, 2] = ![0, 2] := by
  rw [anonymousReserve_alloc_eq_reserveAllocation (by norm_num),
    anonymousReserve_pay_eq_reservePayment (by norm_num)]
  have hw : vickreyWinner (![0, 2] : Fin 2 → ℝ) = 1 := by rw [vickreyWinner_finTwo]; norm_num
  have hp : vickreyPrice (![0, 2] : Fin 2 → ℝ) = 0 := by rw [vickreyPrice_finTwo]; norm_num
  constructor <;> ext i <;> fin_cases i <;> norm_num [reserveAllocation, reservePayment, hw, hp]

/-- With bids `(-2, -5)` and reserve `-4`, the filtered bids are `(-2, -1)`. The second
bidder wins under the filtered rule, which collects `-2`; the usual reserve receipt is `-4`. -/
example : eagerWinner (fun _ : Fin 2 => (-4 : ℝ)) ![-2, -5] = 1 ∧
    ∑ i, (anonymousReserve 2 (-4)).pay ![-2, -5] i = -2 ∧
    reserveReceipt (-4) (![-2, -5] : Fin 2 → ℝ) = -4 := by
  have hf : filteredBid (fun _ : Fin 2 => (-4 : ℝ)) ![-2, -5] = ![-2, -1] := by
    ext i
    fin_cases i <;> norm_num [filteredBid]
  have hs : HasSurvivor (fun _ : Fin 2 => (-4 : ℝ)) ![-2, -5] :=
    ⟨0, by norm_num⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [eagerWinner, hf, vickreyWinner_finTwo]
    norm_num
  · change ∑ i, (eagerReserve 2 (fun _ => -4)).pay ![-2, -5] i = -2
    rw [revenue_eq, ite_eq_left hs]
    change max (-4 : ℝ) (vickreyPrice (filteredBid _ _)) = -2
    rw [hf, vickreyPrice_finTwo]
    norm_num
  · rw [reserveReceipt_finTwo]
    norm_num

private noncomputable abbrev μU : Measure (Fin 2 → ℝ) :=
  Measure.pi fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)

private instance : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Icc]⟩

private lemma ae_mem_unit : ∀ᵐ t ∂μU, ∀ i, t i ∈ Icc (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  have hν : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) 1)), s ∈ Icc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  have hmp := measurePreserving_eval (fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) i
  rw [← hmp.map_eq] at hν
  exact (ae_map_iff hmp.measurable.aemeasurable measurableSet_Icc).mp hν

private lemma hnnU : ∀ᵐ t ∂μU, ∀ i, 0 ≤ t i := by
  filter_upwards [ae_mem_unit] with t ht i using (ht i).1

private lemma hintU (i : Fin 2) : Integrable (fun t : Fin 2 → ℝ => t i) μU := by
  refine Integrable.of_bound (measurable_pi_apply i).aestronglyMeasurable 1 ?_
  filter_upwards [ae_mem_unit] with t ht
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(ht i).1], (ht i).2⟩

/-- **AR for two uniform bidders is `5 / 12`**, from the reserve-revenue curve. -/
theorem anonymousReserveBenchmark_uniformTwo : anonymousReserveBenchmark μU = 5 / 12 := by
  rw [anonymousReserveBenchmark_eq_iSup_reserveReceipt hnnU hintU]
  change (⨆ r : ℝ, uniformTwoReserveRevenue r) = 5 / 12
  have hbdd : BddAbove (range uniformTwoReserveRevenue) :=
    ⟨5 / 12, by rintro _ ⟨r, rfl⟩; exact uniformTwoReserveRevenue_le r⟩
  refine le_antisymm (ciSup_le uniformTwoReserveRevenue_le) ?_
  rw [← uniformTwoReserveRevenue_half]
  exact le_ciSup hbdd (1 / 2)

/-- Every posted price earns at most `5 / 12`, and personalized reserves earn at least `5 / 12`. -/
example : (⨆ p : ℝ, ∫ v, anonymousReceipt p v ∂μU) ≤ 5 / 12 ∧
    5 / 12 ≤ personalizedReserveBenchmark μU := by
  rw [← anonymousReserveBenchmark_uniformTwo]
  exact ⟨iSup_anonymousReceipt_le hnnU hintU,
    anonymousReserveBenchmark_le_personalized hnnU hintU⟩

/-- The benchmark is a genuine least upper bound here, not a junk value. -/
example : IsLUB (range fun ρ : {ρ : ℝ // 0 ≤ ρ} => eagerReserveRevenue μU (fun _ => (ρ : ℝ)))
    (5 / 12) := by
  rw [← anonymousReserveBenchmark_uniformTwo]
  exact isLUB_ciSup (bddAbove_anonymousReserveRevenue hnnU hintU)
