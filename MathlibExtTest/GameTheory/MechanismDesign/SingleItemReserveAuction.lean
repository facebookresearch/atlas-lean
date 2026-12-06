/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SingleItemReserveAuction
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set Function
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction
open MathlibExt.GameTheory.MechanismDesign.SingleItemReserveAuction

/-! ## The uniform law on `[0, 1]`: virtual value `2 t - 1`, reserve `1 / 2` -/

theorem reserve_unit_integral_eq_one : ∫ _ in (0 : ℝ)..1, (1 : ℝ) = 1 := by simp

theorem reserve_virtualValue_unit (hf : ∫ _ in (0 : ℝ)..1, (1 : ℝ) = 1) (t : ℝ) :
    virtualValue (fun _ => (1 : ℝ)) 0 1 hf t = 2 * t - 1 := by
  unfold virtualValue
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  ring

theorem reserve_unit_hreg :
    MonotoneOn (virtualValue (fun _ => (1 : ℝ)) 0 1 reserve_unit_integral_eq_one) (Icc 0 1) :=
  fun s _ t _ hst => by rw [reserve_virtualValue_unit, reserve_virtualValue_unit]; linarith

theorem reserve_unit_strict :
    StrictMonoOn (virtualValue (fun _ => (1 : ℝ)) 0 1 reserve_unit_integral_eq_one) (Icc 0 1) :=
  fun s _ t _ hst => by rw [reserve_virtualValue_unit, reserve_virtualValue_unit]; linarith

/-! ## Boundary: a weakly regular law with a flat virtual interval

The density `flatG` on `[0, 7/5]` is `1` on `[0, 3/5]`, `(4/25) / (t - 1/5) ^ 2` on
`[3/5, 4/5]` and `4/9` on `[4/5, 7/5]`; it is continuous, positive and has mass one. Its virtual
value is `2t - 1`, then the constant `1/5`, then `2t - 7/5`: nondecreasing, flat on
`[3/5, 4/5]`, and zero at the reserve `1/2`. At reports `(13/20, 3/4)` on the flat piece the
virtual-score auction gives the item to bidder `0` (least index), the reserve auction to the
higher report, bidder `1`; both attain the virtual surplus `1/5`, and the two auctions raise the
same expected revenue. -/

noncomputable def flatG (t : ℝ) : ℝ := (4 / 25) / min (max ((t - 1 / 5) ^ 2) (4 / 25)) (9 / 25)

theorem flatG_den_pos (t : ℝ) : 0 < min (max ((t - 1 / 5) ^ 2) (4 / 25)) (9 / 25) :=
  lt_min (lt_of_lt_of_le (by norm_num) (le_max_right _ _)) (by norm_num)

theorem flatG_pos (t : ℝ) : 0 < flatG t := div_pos (by norm_num) (flatG_den_pos t)

theorem continuous_flatG : Continuous flatG :=
  continuous_const.div
    ((((continuous_id.sub continuous_const).pow 2).max continuous_const).min continuous_const)
    fun t => (flatG_den_pos t).ne'

theorem flatG_low {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 3 / 5) : flatG t = 1 := by
  have hs : (t - 1 / 5) ^ 2 ≤ 4 / 25 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ t + 1 / 5) (by linarith : (0 : ℝ) ≤ 3 / 5 - t)]
  unfold flatG
  rw [max_eq_right hs, min_eq_left (by norm_num)]
  norm_num

theorem flatG_mid {t : ℝ} (h0 : 3 / 5 ≤ t) (h1 : t ≤ 4 / 5) :
    flatG t = (4 / 25) / (t - 1 / 5) ^ 2 := by
  have hs : 4 / 25 ≤ (t - 1 / 5) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ t - 3 / 5) (by linarith : (0 : ℝ) ≤ t + 1 / 5)]
  have hs' : (t - 1 / 5) ^ 2 ≤ 9 / 25 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ t + 2 / 5) (by linarith : (0 : ℝ) ≤ 4 / 5 - t)]
  unfold flatG
  rw [max_eq_left hs, min_eq_left hs']

theorem flatG_high {t : ℝ} (h0 : 4 / 5 ≤ t) : flatG t = 4 / 9 := by
  have hs : 9 / 25 ≤ (t - 1 / 5) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ t - 4 / 5) (by linarith : (0 : ℝ) ≤ t + 2 / 5)]
  have hs4 : 4 / 25 ≤ (t - 1 / 5) ^ 2 := le_trans (by norm_num) hs
  unfold flatG
  rw [max_eq_left hs4, min_eq_right hs]
  norm_num

theorem flatG_ii (a b : ℝ) : IntervalIntegrable flatG MeasureTheory.volume a b :=
  continuous_flatG.intervalIntegrable a b

theorem flatG_int_low {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 3 / 5) :
    ∫ t in (0 : ℝ)..x, flatG t = x := by
  rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun t ht => by
    rw [uIcc_of_le h0] at ht
    exact flatG_low ht.1 (ht.2.trans h1)]
  simp

theorem flatG_int_mid {x : ℝ} (h0 : 3 / 5 ≤ x) (h1 : x ≤ 4 / 5) :
    ∫ t in (3 / 5 : ℝ)..x, flatG t = 2 / 5 - (4 / 25) / (x - 1 / 5) := by
  have hderiv : ∀ y : ℝ, 3 / 5 ≤ y → y ≤ 4 / 5 →
      HasDerivAt (fun y => -(4 / 25) * (y - 1 / 5)⁻¹) (flatG y) y := by
    intro y hy1 hy2
    have hy0 : y - 1 / 5 ≠ 0 := by linarith
    have hid : HasDerivAt (fun z : ℝ => z) 1 y := hasDerivAt_id' y
    have h1' : HasDerivAt (fun z : ℝ => (z - 1 / 5)⁻¹) (-1 / (y - 1 / 5) ^ 2) y :=
      (hid.sub_const (1 / 5)).inv hy0
    have h2 : HasDerivAt (fun z : ℝ => -(4 / 25) * (z - 1 / 5)⁻¹)
        (-(4 / 25) * (-1 / (y - 1 / 5) ^ 2)) y := h1'.const_mul (-(4 / 25))
    rw [flatG_mid hy1 hy2]
    convert h2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0
    (fun y hy => (hderiv y hy.1 (hy.2.trans h1)).continuousAt.continuousWithinAt)
    (fun y hy => hderiv y hy.1.le (hy.2.le.trans h1)) (flatG_ii _ _)]
  norm_num [div_eq_mul_inv]
  ring

theorem flatG_int_high {x : ℝ} (h0 : 4 / 5 ≤ x) :
    ∫ t in (4 / 5 : ℝ)..x, flatG t = 4 / 9 * (x - 4 / 5) := by
  rw [intervalIntegral.integral_congr (g := fun _ => (4 / 9 : ℝ)) fun t ht => by
    rw [uIcc_of_le h0] at ht
    exact flatG_high ht.1]
  simp [intervalIntegral.integral_const]
  ring

theorem flatG_one : ∫ t in (0 : ℝ)..7 / 5, flatG t = 1 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 3 / 5) (flatG_ii _ _) (flatG_ii _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (a := 3 / 5) (b := 4 / 5) (flatG_ii _ _)
      (flatG_ii _ _),
    flatG_int_low (by norm_num) le_rfl, flatG_int_mid (x := 4 / 5) (by norm_num) le_rfl,
    flatG_int_high (by norm_num)]
  norm_num

/-- The virtual value of `flatG`: `2t - 1`, then `1/5`, then `2t - 7/5`. -/
theorem virtualValue_flatG {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (7 / 5)) :
    virtualValue flatG 0 (7 / 5) flatG_one t = min (2 * t - 1) (max (1 / 5) (2 * t - 7 / 5)) := by
  unfold virtualValue
  rcases le_total t (3 / 5) with h1 | h1
  · rw [flatG_int_low ht.1 h1, flatG_low ht.1 h1, min_eq_left (by
      linarith [le_max_left (1 / 5 : ℝ) (2 * t - 7 / 5)])]
    ring
  rcases le_total t (4 / 5) with h2 | h2
  · rw [← intervalIntegral.integral_add_adjacent_intervals (b := 3 / 5) (flatG_ii _ _)
      (flatG_ii _ _), flatG_int_low (by norm_num) le_rfl, flatG_int_mid h1 h2, flatG_mid h1 h2,
      max_eq_left (by linarith), min_eq_right (by linarith)]
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 / 5 := ⟨t - 1 / 5, by ring⟩
    have hu : u ≠ 0 := by linarith
    simp only [add_sub_cancel_right]
    field_simp
    ring
  · rw [← intervalIntegral.integral_add_adjacent_intervals (b := 3 / 5) (flatG_ii _ _)
      (flatG_ii _ _), ← intervalIntegral.integral_add_adjacent_intervals (a := 3 / 5) (b := 4 / 5)
      (flatG_ii _ _) (flatG_ii _ _), flatG_int_low (by norm_num) le_rfl,
      flatG_int_mid (x := 4 / 5) (by norm_num) le_rfl, flatG_int_high h2, flatG_high h2,
      max_eq_right (by linarith), min_eq_right (by linarith)]
    ring

theorem flatG_hreg : MonotoneOn (virtualValue flatG 0 (7 / 5) flatG_one) (Icc 0 (7 / 5)) :=
  fun s hs t ht hst => by
    rw [virtualValue_flatG hs, virtualValue_flatG ht]
    exact min_le_min (by linarith) (max_le_max le_rfl (by linarith))

theorem flatG_plateau {t : ℝ} (h1 : 3 / 5 ≤ t) (h2 : t ≤ 4 / 5) :
    virtualValue flatG 0 (7 / 5) flatG_one t = 1 / 5 := by
  rw [virtualValue_flatG ⟨by linarith, by linarith⟩, max_eq_left (by linarith),
    min_eq_right (by linarith)]

/-- The two auctions allocate differently on the flat piece. -/
example : optimalAlloc (fun _ : Fin 2 => flatG) (fun _ => 7 / 5) (fun _ => flatG_one)
      ![13 / 20, 3 / 4] 0 = 1 ∧
    optimalAlloc (fun _ : Fin 2 => flatG) (fun _ => 7 / 5) (fun _ => flatG_one)
      ![13 / 20, 3 / 4] 1 = 0 ∧
    reserveAlloc (1 / 2) (![13 / 20, 3 / 4] : Fin 2 → ℝ) 0 = 0 ∧
    reserveAlloc (1 / 2) (![13 / 20, 3 / 4] : Fin 2 → ℝ) 1 = 1 := by
  have e : (fun j => score (fun _ : Fin 2 => flatG) (fun _ => 7 / 5) (fun _ => flatG_one) j
      ((![13 / 20, 3 / 4] : Fin 2 → ℝ) j)) = ![1 / 5, 1 / 5] := by
    funext j
    fin_cases j
    · exact (score_of_mem (f := fun _ : Fin 2 => flatG) (h := fun _ => 7 / 5)
        (hf1 := fun _ => flatG_one) 0 ⟨by norm_num, by norm_num⟩).trans
        (flatG_plateau (by norm_num) (by norm_num))
    · exact (score_of_mem (f := fun _ : Fin 2 => flatG) (h := fun _ => 7 / 5)
        (hf1 := fun _ => flatG_one) 1 ⟨by norm_num, by norm_num⟩).trans
        (flatG_plateau (by norm_num) (by norm_num))
  refine ⟨?_, ?_, ?_, ?_⟩
  · change scoreWinAlloc _ 0 = 1
    rw [e]
    exact scoreWinAlloc_of_isScoreWinner ⟨by norm_num, fun j => by fin_cases j <;> norm_num,
      fun j hj => absurd hj (Fin.not_lt_zero j)⟩
  · change scoreWinAlloc _ 1 = 0
    rw [e]
    exact scoreWinAlloc_of_not_isScoreWinner fun hw => by
      have h := hw.2.2 0 (by decide)
      norm_num at h
  · exact scoreWinAlloc_of_not_isScoreWinner fun hw => by
      have h := hw.2.1 1
      norm_num [reserveScore] at h
  · exact scoreWinAlloc_of_isScoreWinner ⟨by norm_num [reserveScore],
      fun j => by fin_cases j <;> norm_num [reserveScore],
      fun j hj => by
        fin_cases j
        · norm_num [reserveScore]
        · exact absurd hj (by decide)⟩

/-- Weak regularity on the flat law: equal expected revenue, with reserve `1/2`. -/
example (n : ℕ) :
    ∫ t, ∑ i, reservePay (1 / 2) t i
        ∂(Measure.pi (valueLaw (fun _ : Fin n => flatG) (fun _ => 0) (fun _ => 7 / 5))) =
      ∫ t, ∑ i, optimalPay (fun _ => flatG) (fun _ => 7 / 5) (fun _ => flatG_one) t i
        ∂(Measure.pi (valueLaw (fun _ : Fin n => flatG) (fun _ => 0) (fun _ => 7 / 5))) :=
  integral_sum_reservePay_eq_optimal (by norm_num) continuous_flatG.continuousOn
    (fun t _ => flatG_pos t) flatG_hreg
    (fun t ht htr => by
      rw [virtualValue_flatG ht]
      exact (min_le_left _ _).trans (by linarith))
    (fun t ht hrt => by
      rw [virtualValue_flatG ht]
      exact le_min (by linarith) ((by norm_num : (0 : ℝ) ≤ 1 / 5).trans (le_max_left _ _)))

theorem reserve_unit_zero :
    virtualValue (fun _ => (1 : ℝ)) 0 1 reserve_unit_integral_eq_one (1 / 2) = 0 := by
  rw [reserve_virtualValue_unit]; norm_num

/-- Strict regularity: on the box, the optimal payment is the second-price-with-reserve
payment at `r = 1/2`. -/
example (n : ℕ) {t : Fin n → ℝ} (ht : ∀ j, t j ∈ Icc 0 1) (i : Fin n) :
    optimalPay (fun _ => fun _ => (1 : ℝ)) (fun _ => 1) (fun _ => reserve_unit_integral_eq_one)
        t i =
      reservePrice (1 / 2) t i * reserveAlloc (1 / 2) t i :=
  optimalPay_eq_reservePrice_mul reserve_unit_strict ⟨by norm_num, by norm_num⟩ reserve_unit_zero
    ht i

/-- Weak regularity: the reserve auction raises the optimal revenue. -/
example (n : ℕ) :
    ∫ t, ∑ i, reservePay (1 / 2) t i
        ∂(Measure.pi (valueLaw (fun _ : Fin n => fun _ => (1 : ℝ)) (fun _ => 0) (fun _ => 1))) =
      ∫ t, ∑ i, optimalPay (fun _ => fun _ => (1 : ℝ)) (fun _ => 1)
          (fun _ => reserve_unit_integral_eq_one) t i
        ∂(Measure.pi (valueLaw (fun _ : Fin n => fun _ => (1 : ℝ)) (fun _ => 0) (fun _ => 1))) :=
  integral_sum_reservePay_eq_optimal one_pos continuousOn_const (fun _ _ => one_pos)
    reserve_unit_hreg
    (fun t _ ht => by rw [reserve_virtualValue_unit]; linarith)
    (fun t _ ht => by rw [reserve_virtualValue_unit]; linarith)

/-! ## Boundary: a report equal to the reserve has zero score and does not sell -/

example : reserveAlloc (1 / 2) (![1 / 2] : Fin 1 → ℝ) 0 = 0 :=
  scoreWinAlloc_of_not_isScoreWinner fun hw => by
    have h := hw.1
    norm_num [reserveScore] at h

/-- One bidder above the reserve wins and pays the reserve. -/
example : reserveAlloc (1 / 2) (![4 / 5] : Fin 1 → ℝ) 0 = 1 ∧
    reservePay (1 / 2) (![4 / 5] : Fin 1 → ℝ) 0 = 1 / 2 := by
  have hw : reserveAlloc (1 / 2) (![4 / 5] : Fin 1 → ℝ) 0 = 1 :=
    scoreWinAlloc_of_isScoreWinner ⟨by norm_num [reserveScore],
      fun j => by fin_cases j; norm_num [reserveScore],
      fun j hj => absurd hj (Fin.not_lt_zero j)⟩
  refine ⟨hw, ?_⟩
  rw [reservePay_eq_reservePrice_mul (by norm_num) _ 0 (by norm_num), hw, mul_one]
  have he : (Finset.univ.erase (0 : Fin 1)) = ∅ := by decide
  rw [reservePrice, he, Finset.fold_empty]

/-- Two bidders, the highest report exactly at the reserve: no sale. -/
example (i : Fin 2) : reserveAlloc (1 / 2) (![1 / 2, 2 / 5] : Fin 2 → ℝ) i = 0 :=
  scoreWinAlloc_of_not_isScoreWinner fun hw => by
    have h1 := hw.1
    fin_cases i <;> norm_num [reserveScore] at h1

/-! ## Exercise: a second-price-with-reserve payment -/

example : reservePay (1 / 2) (![4 / 5, 3 / 5] : Fin 2 → ℝ) 0 = 3 / 5 := by
  rw [reservePay_eq_reservePrice_mul (by norm_num) _ 0 (by norm_num)]
  have hw : reserveAlloc (1 / 2) (![4 / 5, 3 / 5] : Fin 2 → ℝ) 0 = 1 :=
    scoreWinAlloc_of_isScoreWinner ⟨by norm_num [reserveScore],
      fun j => by fin_cases j <;> norm_num [reserveScore],
      fun j hj => absurd hj (Fin.not_lt_zero j)⟩
  have hp : reservePrice (1 / 2) (![4 / 5, 3 / 5] : Fin 2 → ℝ) 0 = 3 / 5 := by
    have he : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [reservePrice, he, Finset.fold_singleton]
    norm_num
  rw [hw, hp, mul_one]

/-- The reserve auction is DSIC, ex-post IR and normalized for every bidder count. -/
example (n : ℕ) (r : ℝ) : (reserveMechanism (n := n) r).IsDSIC ∧
    (reserveMechanism (n := n) r).IsIndividuallyRational ∧
    (reserveMechanism (n := n) r).IsNormalized :=
  ⟨reserveMechanism_isDSIC r, reserveMechanism_isIndividuallyRational r,
    reserveMechanism_isNormalized r⟩
