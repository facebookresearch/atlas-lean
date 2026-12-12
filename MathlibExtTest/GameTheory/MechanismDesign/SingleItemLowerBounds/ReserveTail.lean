/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.ReserveTail

namespace MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.ReserveTail

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-! ## The second-highest bid -/

-- With bids `3, 1, 2`, the second-highest bid is at most `2` but not at most `3 / 2`.
example : secondHighestBid ![(3 : ℝ), 1, 2] ≤ 2 := by
  refine secondHighestBid_le_of_forall_ne (by norm_num) 0 fun j hj => ?_
  fin_cases j <;> simp_all

example : ¬ secondHighestBid ![(3 : ℝ), 1, 2] ≤ 3 / 2 := by
  rw [not_le, lt_secondHighestBid_iff (by norm_num)]
  exact ⟨0, 2, by decide, by norm_num, by norm_num⟩

/-! ## Point masses: the reserve auction is a posted price above the second value -/

private noncomputable def twoPoints : Fin 2 → Measure ℝ := ![Measure.dirac 2, Measure.dirac 1]

private instance (i : Fin 2) : IsProbabilityMeasure (twoPoints i) := by
  fin_cases i
  · change IsProbabilityMeasure (Measure.dirac (2 : ℝ)); infer_instance
  · change IsProbabilityMeasure (Measure.dirac (1 : ℝ)); infer_instance

private theorem twoPoints_ae : ∀ᵐ b ∂Measure.pi twoPoints, b 0 = 2 ∧ b 1 = 1 := by
  have h := ae_forall_mem_of_ae twoPoints (s := ![{2}, {1}]) (by
    intro i
    fin_cases i
    · exact (ae_dirac_iff (measurableSet_singleton 2)).mpr rfl
    · exact (ae_dirac_iff (measurableSet_singleton 1)).mpr rfl)
  filter_upwards [h] with b hb
  exact ⟨by simpa using hb 0, by simpa using hb 1⟩

private theorem twoPoints_second : ∀ᵐ b ∂Measure.pi twoPoints, secondHighestBid b ≤ 1 := by
  filter_upwards [twoPoints_ae] with b hb
  refine secondHighestBid_le_of_forall_ne zero_le_one 0 fun j hj => ?_
  fin_cases j <;> simp_all

-- The reserve `3 / 2` lies above the second value `1`: it sells to the value-`2` buyer at the
-- reserve, so it earns exactly `3 / 2`.
example : ∫ b, reserveReceipt (3 / 2) b ∂Measure.pi twoPoints = 3 / 2 := by
  rw [integral_reserveReceipt_of_secondHighestBid_le twoPoints twoPoints_second (by norm_num)
    (by norm_num), Fin.prod_univ_two]
  change (3 / 2 : ℝ) * (1 - (Measure.dirac (2 : ℝ)).real (Iio (3 / 2)) *
    (Measure.dirac (1 : ℝ)).real (Iio (3 / 2))) = 3 / 2
  simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]
  norm_num

-- Boundary: a reserve exactly at the top atom `2` still sells (ties buy).
example : ∫ b, reserveReceipt 2 b ∂Measure.pi twoPoints = 2 := by
  rw [integral_reserveReceipt_of_secondHighestBid_le twoPoints twoPoints_second (by norm_num)
    (by norm_num), Fin.prod_univ_two]
  change (2 : ℝ) * (1 - (Measure.dirac (2 : ℝ)).real (Iio 2) *
    (Measure.dirac (1 : ℝ)).real (Iio 2)) = 2
  simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]

-- The extended benchmark is bounded by a uniform real bound, and bounds anonymous pricing.
example : anonymousReserveBenchmark twoPoints ≤ ENNReal.ofReal 2 := by
  refine anonymousReserveBenchmark_le_ofReal twoPoints twoPoints_second fun r hr => ?_
  refine (integral_mono_ae (integrable_reserveReceipt_of_secondHighestBid_le twoPoints
    twoPoints_second hr) (integrable_const (2 : ℝ)) ?_).trans (by simp)
  filter_upwards [twoPoints_ae, twoPoints_second] with b hb hp
  rw [reserveReceipt_eq_ite hr]
  split_ifs with h
  · have hb2 : highestBid b ≤ 2 := by
      refine (Finset.sup_le fun i _ => ?_ : _ ≤ (2 : NNReal))
      fin_cases i <;> simp [hb.1, hb.2]
    exact max_le (h.trans hb2) (hp.trans (by norm_num))
  · norm_num

example : anonymousPricingBenchmark twoPoints ≤ anonymousReserveBenchmark twoPoints :=
  anonymousPricingBenchmark_le_anonymousReserveBenchmark twoPoints

/-! ## The discrete layer cake -/

-- Grid `0, 1, 2`, a point on the grid: `max 0 1 ≤ 0 + 1 * [0 < 1] + 1 * [1 < 1] = 1`, with
-- equality. The inclusive indicator `[1 ≤ 1]` would give `2`.
example : max ((fun m : ℕ => (m : ℝ)) 0) 1 ≤ (fun m : ℕ => (m : ℝ)) 0 +
    ∑ m ∈ Finset.Ico 0 2, ((fun m : ℕ => (m : ℝ)) (m + 1) - (fun m : ℕ => (m : ℝ)) m) *
      (if (fun m : ℕ => (m : ℝ)) m < 1 then 1 else 0) :=
  max_le_grid_sum _ (by norm_num) (fun m _ => by push_cast; linarith) (by norm_num)

example : (fun m : ℕ => (m : ℝ)) 0 +
    ∑ m ∈ Finset.Ico 0 2, ((fun m : ℕ => (m : ℝ)) (m + 1) - (fun m : ℕ => (m : ℝ)) m) *
      (if (fun m : ℕ => (m : ℝ)) m < 1 then 1 else 0) = 1 := by
  simp

-- Between grid points and below the grid.
example : max ((fun m : ℕ => (m : ℝ)) 0) (3 / 2) ≤ (fun m : ℕ => (m : ℝ)) 0 +
    ∑ m ∈ Finset.Ico 0 2, ((fun m : ℕ => (m : ℝ)) (m + 1) - (fun m : ℕ => (m : ℝ)) m) *
      (if (fun m : ℕ => (m : ℝ)) m < 3 / 2 then 1 else 0) :=
  max_le_grid_sum _ (by norm_num) (fun m _ => by push_cast; linarith) (by norm_num)

example : max ((fun m : ℕ => (m : ℝ)) 1) (-1) ≤ (fun m : ℕ => (m : ℝ)) 1 +
    ∑ m ∈ Finset.Ico 1 2, ((fun m : ℕ => (m : ℝ)) (m + 1) - (fun m : ℕ => (m : ℝ)) m) *
      (if (fun m : ℕ => (m : ℝ)) m < -1 then 1 else 0) :=
  max_le_grid_sum _ (by norm_num) (fun m _ => by push_cast; linarith) (by norm_num)

-- Control: without `x ≤ a K` the inequality fails (`a m = m`, `k = 0`, `K = 1`, `x = 5`).
example : ¬ (max ((fun m : ℕ => (m : ℝ)) 0) 5 ≤ (fun m : ℕ => (m : ℝ)) 0 +
    ∑ m ∈ Finset.Ico 0 1, ((fun m : ℕ => (m : ℝ)) (m + 1) - (fun m : ℕ => (m : ℝ)) m) *
      (if (fun m : ℕ => (m : ℝ)) m < 5 then 1 else 0)) := by
  simp [Finset.filter_singleton]

/-! ## The grid bound on the point masses -/

private theorem twoPoints_second_ge : ∀ᵐ b ∂Measure.pi twoPoints, 1 ≤ secondHighestBid b := by
  filter_upwards [twoPoints_ae] with b hb
  refine le_of_forall_lt fun x hx => ?_
  rcases lt_or_ge x 0 with h | h
  · exact h.trans_le (MathlibExt.Probability.OrderStatistics.secondHighestBid_nonneg b)
  · rw [lt_secondHighestBid_iff h]
    exact ⟨0, 1, by decide, by rw [hb.1]; linarith, by rw [hb.2]; exact hx⟩

-- Strict versus inclusive tail of the second-highest value at the grid point `1`.
private theorem twoPoints_strict_tail :
    (Measure.pi twoPoints).real {b | (1 : ℝ) < secondHighestBid b} = 0 := by
  rw [measureReal_eq_zero_iff, ← compl_mem_ae_iff]
  filter_upwards [twoPoints_second] with b hb
  exact not_lt.2 hb

example : (Measure.pi twoPoints).real {b | (1 : ℝ) ≤ secondHighestBid b} = 1 := by
  rw [measureReal_def, measure_congr (show {b | (1 : ℝ) ≤ secondHighestBid b} =ᵐ[_] univ from
    by filter_upwards [twoPoints_second_ge] with b hb; simp [hb])]
  simp

/-- The grid `0, 1, 2` with `D = 1, 1`, `C = 1, 0`: cell bounds `1` and `2`, so `A = 2`. -/
private theorem twoPoints_grid {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 2) :
    ∫ b, reserveReceipt r b ∂Measure.pi twoPoints ≤ 2 := by
  refine reserveRevenue_le_of_grid twoPoints (fun m => (m : ℝ)) 2 (by norm_num) (by norm_num)
    (fun m _ => by push_cast; linarith) ?_ (fun _ => 1) (fun m => if m = 0 then 1 else 0)
    le_rfl (fun _ _ => measureReal_le_one) ?_ ?_ hr0 (by norm_num; exact hr)
  · filter_upwards [twoPoints_second] with b hb
    norm_num; linarith
  · intro m hm
    interval_cases m
    · simp
    · simpa using twoPoints_strict_tail.le
  · intro k hk
    interval_cases k <;> simp

-- An interior reserve, and the two ends of the grid.
example : ∫ b, reserveReceipt (3 / 2) b ∂Measure.pi twoPoints ≤ 2 :=
  twoPoints_grid (by norm_num) (by norm_num)

example : ∫ b, reserveReceipt 0 b ∂Measure.pi twoPoints ≤ 2 := twoPoints_grid le_rfl (by norm_num)

-- At the last grid point the bound is attained: the reserve `2` earns `2`.
example : ∫ b, reserveReceipt 2 b ∂Measure.pi twoPoints ≤ 2 ∧
    ∫ b, reserveReceipt 2 b ∂Measure.pi twoPoints = 2 := by
  refine ⟨twoPoints_grid (by norm_num) le_rfl, ?_⟩
  rw [integral_reserveReceipt_of_secondHighestBid_le twoPoints twoPoints_second (by norm_num)
    (by norm_num), Fin.prod_univ_two]
  change (2 : ℝ) * (1 - (Measure.dirac (2 : ℝ)).real (Iio 2) *
    (Measure.dirac (1 : ℝ)).real (Iio 2)) = 2
  simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]

-- Control: the first cell bound `1` alone is not a uniform bound.
example : ¬ ∀ r, 0 ≤ r → r ≤ 2 → ∫ b, reserveReceipt r b ∂Measure.pi twoPoints ≤ 1 := by
  intro h
  have h2 := h 2 (by norm_num) le_rfl
  rw [integral_reserveReceipt_of_secondHighestBid_le twoPoints twoPoints_second (by norm_num)
    (by norm_num), Fin.prod_univ_two] at h2
  change (2 : ℝ) * (1 - (Measure.dirac (2 : ℝ)).real (Iio 2) *
    (Measure.dirac (1 : ℝ)).real (Iio 2)) ≤ 1 at h2
  simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio] at h2

-- The integral at a reserve is below the benchmark, with no integrability hypothesis.
example : ENNReal.ofReal (∫ b, reserveReceipt (3 / 2) b ∂Measure.pi twoPoints) ≤
    anonymousReserveBenchmark twoPoints :=
  ofReal_integral_reserveReceipt_le_benchmark twoPoints (by norm_num)

/-! ## Offers in index order -/

-- Offer `2` to the value-`2` buyer, then `1`: the first buyer always accepts.
example : sequentialPostedPriceRevenue twoPoints 1 ![2, 1] = 2 := by
  rw [sequentialPostedPriceRevenue_one_eq, Fin.sum_univ_two, Fin.prod_univ_two,
    Fin.prod_univ_two]
  change (2 : ℝ) * ((Measure.dirac (2 : ℝ)).real (Ici 2) * ((if (0 : Fin 2) < 0 then
      (Measure.dirac (2 : ℝ)).real (Iio 2) else 1) * (if (1 : Fin 2) < 0 then
      (Measure.dirac (1 : ℝ)).real (Iio 1) else 1))) +
    1 * ((Measure.dirac (1 : ℝ)).real (Ici 1) * ((if (0 : Fin 2) < 1 then
      (Measure.dirac (2 : ℝ)).real (Iio 2) else 1) * (if (1 : Fin 2) < 1 then
      (Measure.dirac (1 : ℝ)).real (Iio 1) else 1))) = 2
  simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio,
    Measure.dirac_apply' _ measurableSet_Ici]

-- Offer `3` first (refused), then `1`: only the second buyer buys.
example : sequentialPostedPriceRevenue twoPoints 1 ![3, 1] = 1 := by
  rw [sequentialPostedPriceRevenue_one_eq, Fin.sum_univ_two, Fin.prod_univ_two,
    Fin.prod_univ_two]
  change (3 : ℝ) * ((Measure.dirac (2 : ℝ)).real (Ici 3) * ((if (0 : Fin 2) < 0 then
      (Measure.dirac (2 : ℝ)).real (Iio 3) else 1) * (if (1 : Fin 2) < 0 then
      (Measure.dirac (1 : ℝ)).real (Iio 1) else 1))) +
    1 * ((Measure.dirac (1 : ℝ)).real (Ici 1) * ((if (0 : Fin 2) < 1 then
      (Measure.dirac (2 : ℝ)).real (Iio 3) else 1) * (if (1 : Fin 2) < 1 then
      (Measure.dirac (1 : ℝ)).real (Iio 1) else 1))) = 1
  simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio,
    Measure.dirac_apply' _ measurableSet_Ici]
  norm_num

/-! ## Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.reserveRevenue_le_of_grid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reserveRevenue_le_of_grid

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.anonymousReserveBenchmark_le_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms anonymousReserveBenchmark_le_ofReal

end MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.ReserveTail
