/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction

open MeasureTheory Set Function
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction

/-! ## Exercise: virtual values of uniform laws -/

theorem uniform_integral_eq_one {b : ℝ} (hb : 0 < b) : ∫ _ in (0 : ℝ)..b, 1 / b = 1 := by
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp

/-- The uniform law on `[0, b]` has virtual value `2 t - b`. -/
theorem virtualValue_uniform {b : ℝ} (hb : 0 < b) (hf : ∫ _ in (0 : ℝ)..b, 1 / b = 1) (t : ℝ) :
    virtualValue (fun _ => 1 / b) 0 b hf t = 2 * t - b := by
  unfold virtualValue
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp
  ring

theorem unit_integral_eq_one : ∫ _ in (0 : ℝ)..1, (1 : ℝ) = 1 := by simp

/-- The uniform law on `[0, 1]` has virtual value `2 t - 1`, zero at the reserve `1 / 2`. -/
theorem virtualValue_unit (hf : ∫ _ in (0 : ℝ)..1, (1 : ℝ) = 1) (t : ℝ) :
    virtualValue (fun _ => (1 : ℝ)) 0 1 hf t = 2 * t - 1 := by
  unfold virtualValue
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  ring

/-! ## Boundary: no positive score, so no sale -/

example (i : Fin 2) : scoreWinAlloc ![(-1 : ℝ), -2] i = 0 :=
  scoreWinAlloc_of_not_isScoreWinner fun hw => by
    have h := hw.1
    fin_cases i <;> norm_num at h

/-! ## Boundary: equal positive scores are tied by the least index -/

example : scoreWinAlloc ![(1 : ℝ), 1] 0 = 1 :=
  scoreWinAlloc_of_isScoreWinner ⟨by norm_num, fun j => by fin_cases j <;> norm_num,
    fun j hj => absurd hj (Fin.not_lt_zero j)⟩

example : scoreWinAlloc ![(1 : ℝ), 1] 1 = 0 :=
  scoreWinAlloc_of_not_isScoreWinner fun hw => by
    have h := hw.2.2 0 (by decide)
    norm_num at h

/-! ## Boundary: coordinates in `[0, 1]` that violate the capacity -/

example : (![1, 1] : Fin 2 → ℝ) ∉ feasibleSet (Fin 2) := by
  intro h
  have h2 := h.2
  simp [Fin.sum_univ_two] at h2
  norm_num at h2

example (i : Fin 2) : (![1, 1] : Fin 2 → ℝ) i ∈ Icc (0 : ℝ) 1 := by
  fin_cases i <;> norm_num

/-! ## Boundaries on the uniform law, for the virtual-score auction itself

For uniform values on `[0, 1]` the virtual score of a report `z ∈ [0, 1]` is `2z - 1`. -/

theorem unit_score {n : ℕ} (j : Fin n) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    score (fun _ : Fin n => fun _ => (1 : ℝ)) (fun _ => 1) (fun _ => unit_integral_eq_one) j z =
      2 * z - 1 :=
  (score_of_mem j hz).trans (virtualValue_unit _ z)

/-- Reports `(1/4, 1/3)` have negative virtual scores: the item is withheld. -/
example : optimalAlloc (fun _ : Fin 2 => fun _ => (1 : ℝ)) (fun _ => 1)
      (fun _ => unit_integral_eq_one) ![1 / 4, 1 / 3] 0 = 0 ∧
    optimalAlloc (fun _ : Fin 2 => fun _ => (1 : ℝ)) (fun _ => 1)
      (fun _ => unit_integral_eq_one) ![1 / 4, 1 / 3] 1 = 0 := by
  have e : (fun j => score (fun _ : Fin 2 => fun _ => (1 : ℝ)) (fun _ => 1)
      (fun _ => unit_integral_eq_one) j ((![1 / 4, 1 / 3] : Fin 2 → ℝ) j)) = ![-1 / 2, -1 / 3] := by
    funext j
    fin_cases j
    · exact (unit_score 0 ⟨by norm_num, by norm_num⟩).trans (by norm_num)
    · exact (unit_score 1 ⟨by norm_num, by norm_num⟩).trans (by norm_num)
  refine ⟨?_, ?_⟩ <;>
  · change scoreWinAlloc _ _ = 0
    rw [e]
    exact scoreWinAlloc_of_not_isScoreWinner fun hw => by
      have h := hw.1
      norm_num at h

/-- A single report `1/2` has virtual score exactly `0`: the item is withheld. -/
example : optimalAlloc (fun _ : Fin 1 => fun _ => (1 : ℝ)) (fun _ => 1)
    (fun _ => unit_integral_eq_one) ![1 / 2] 0 = 0 := by
  have e : (fun j => score (fun _ : Fin 1 => fun _ => (1 : ℝ)) (fun _ => 1)
      (fun _ => unit_integral_eq_one) j ((![1 / 2] : Fin 1 → ℝ) j)) = ![0] := by
    funext j
    fin_cases j
    exact (unit_score 0 ⟨by norm_num, by norm_num⟩).trans (by norm_num)
  change scoreWinAlloc _ _ = 0
  rw [e]
  exact scoreWinAlloc_of_not_isScoreWinner fun hw => by
    have h := hw.1
    norm_num at h

/-- Two equal reports `3/4`: the least index wins. -/
example : optimalAlloc (fun _ : Fin 2 => fun _ => (1 : ℝ)) (fun _ => 1)
      (fun _ => unit_integral_eq_one) ![3 / 4, 3 / 4] 0 = 1 ∧
    optimalAlloc (fun _ : Fin 2 => fun _ => (1 : ℝ)) (fun _ => 1)
      (fun _ => unit_integral_eq_one) ![3 / 4, 3 / 4] 1 = 0 := by
  have e : (fun j => score (fun _ : Fin 2 => fun _ => (1 : ℝ)) (fun _ => 1)
      (fun _ => unit_integral_eq_one) j ((![3 / 4, 3 / 4] : Fin 2 → ℝ) j)) = ![1 / 2, 1 / 2] := by
    funext j
    fin_cases j
    · exact (unit_score 0 ⟨by norm_num, by norm_num⟩).trans (by norm_num)
    · exact (unit_score 1 ⟨by norm_num, by norm_num⟩).trans (by norm_num)
  refine ⟨?_, ?_⟩
  · change scoreWinAlloc _ 0 = 1
    rw [e]
    exact scoreWinAlloc_of_isScoreWinner ⟨by norm_num, fun j => by fin_cases j <;> norm_num,
      fun j hj => absurd hj (Fin.not_lt_zero j)⟩
  · change scoreWinAlloc _ 1 = 0
    rw [e]
    exact scoreWinAlloc_of_not_isScoreWinner fun hw => by
      have h := hw.2.2 0 (by decide)
      norm_num at h

/-! ## Exercise: two heterogeneous bidders with different scoring functions

Bidder `0` is uniform on `[0, 1]` (virtual value `2 t - 1`), bidder `1` uniform on `[0, 2]`
(virtual value `2 t - 2`). At reports `(7/10, 1)` the scores are `2/5` and `0`: the lower
report wins. -/

def hetH : Fin 2 → ℝ := ![1, 2]

noncomputable def hetF : Fin 2 → ℝ → ℝ := fun i _ => 1 / hetH i

theorem hetH_pos (i : Fin 2) : 0 < hetH i := by
  fin_cases i <;> norm_num [hetH]

theorem hetF_one (i : Fin 2) : ∫ t in (0 : ℝ)..hetH i, hetF i t = 1 :=
  uniform_integral_eq_one (hetH_pos i)

theorem het_score (i : Fin 2) {z : ℝ} (hz : z ∈ Icc 0 (hetH i)) :
    score hetF hetH hetF_one i z = 2 * z - hetH i :=
  (score_of_mem i hz).trans (virtualValue_uniform (hetH_pos i) (hetF_one i) z)

example : optimalAlloc hetF hetH hetF_one ![7 / 10, 1] 0 = 1 ∧
    optimalAlloc hetF hetH hetF_one ![7 / 10, 1] 1 = 0 := by
  have s0 : score hetF hetH hetF_one 0 (7 / 10) = 2 / 5 := by
    rw [het_score 0 (by norm_num [hetH])]; norm_num [hetH]
  have s1 : score hetF hetH hetF_one 1 1 = 0 := by
    rw [het_score 1 (by norm_num [hetH])]; norm_num [hetH]
  have e : (fun j => score hetF hetH hetF_one j ((![7 / 10, 1] : Fin 2 → ℝ) j)) = ![2 / 5, 0] := by
    funext j
    fin_cases j
    · exact s0
    · exact s1
  refine ⟨?_, ?_⟩
  · change scoreWinAlloc _ 0 = 1
    rw [e]
    exact scoreWinAlloc_of_isScoreWinner ⟨by norm_num, fun j => by fin_cases j <;> norm_num,
      fun j hj => absurd hj (Fin.not_lt_zero j)⟩
  · change scoreWinAlloc _ 1 = 0
    rw [e]
    exact scoreWinAlloc_of_not_isScoreWinner fun hw => by
      have h := hw.1
      norm_num at h

/-! ## Nonvacuity: the uniform law on `[0, 1]`, every bidder count -/

theorem unit_hreg : MonotoneOn (virtualValue (fun _ => (1 : ℝ)) 0 1 unit_integral_eq_one)
    (Icc 0 1) := fun s _ t _ hst => by
  rw [virtualValue_unit, virtualValue_unit]; linarith

/-- The benchmark class is nonempty: the virtual-score auction is admissible. -/
example (n : ℕ) : IsFeasibleBICIR (fun _ : Fin n => fun _ => (1 : ℝ)) (fun _ => 1)
    (optimalAlloc (fun _ => fun _ => 1) (fun _ => 1) fun _ => unit_integral_eq_one)
    (optimalPay (fun _ => fun _ => 1) (fun _ => 1) fun _ => unit_integral_eq_one) :=
  isFeasibleBICIR_optimal (fun _ => one_pos) (fun _ => continuousOn_const)
    (fun _ _ _ => one_pos) (fun _ => unit_hreg)

/-- The optimality theorem applies to every admissible mechanism. -/
example (n : ℕ) {p x : (Fin n → ℝ) → Fin n → ℝ}
    (hadm : IsFeasibleBICIR (fun _ : Fin n => fun _ => (1 : ℝ)) (fun _ => 1) p x) :
    ∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw (fun _ : Fin n => fun _ => (1 : ℝ)) (fun _ => 0)
      (fun _ => 1))) ≤
    ∫ t, ∑ i, optimalPay (fun _ => fun _ => 1) (fun _ => 1) (fun _ => unit_integral_eq_one) t i
      ∂(Measure.pi (valueLaw (fun _ : Fin n => fun _ => (1 : ℝ)) (fun _ => 0) (fun _ => 1))) :=
  integral_sum_pay_le_optimal (fun _ => one_pos) (fun _ => continuousOn_const)
    (fun _ _ _ => one_pos) (fun _ => unit_hreg) hadm

/-! ## Exercise: the payment of a single uniform bidder

One bidder with value uniform on `[0, 1]` wins exactly when the report exceeds `1/2`. At the
report `3/4` Myerson's payment is `3/4 - ∫₀^{3/4} 1[z > 1/2] dz = 1/2`. -/

theorem single_unit_alloc {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    optimalAlloc (fun _ : Fin 1 => fun _ => (1 : ℝ)) (fun _ => 1)
      (fun _ => unit_integral_eq_one) (update ![3 / 4] 0 z) 0 = if 1 / 2 < z then 1 else 0 := by
  have hs : (fun j => score (fun _ : Fin 1 => fun _ => (1 : ℝ)) (fun _ => 1)
      (fun _ => unit_integral_eq_one) j ((update (![3 / 4] : Fin 1 → ℝ) 0 z) j)) =
      ![2 * z - 1] := by
    funext j
    rw [Subsingleton.elim j 0, update_self]
    exact unit_score 0 hz
  change scoreWinAlloc _ 0 = _
  rw [hs]
  split_ifs with h
  · exact scoreWinAlloc_of_isScoreWinner ⟨by norm_num; linarith,
      fun j => by rw [Subsingleton.elim j 0], fun j hj => absurd hj (Fin.not_lt_zero j)⟩
  · exact scoreWinAlloc_of_not_isScoreWinner fun hw => by
      have h1 := hw.1
      norm_num at h1
      linarith

example : optimalPay (fun _ : Fin 1 => fun _ => (1 : ℝ)) (fun _ => 1)
    (fun _ => unit_integral_eq_one) ![3 / 4] 0 = 1 / 2 := by
  set A : ℝ → ℝ := fun z => optimalAlloc (fun _ : Fin 1 => fun _ => (1 : ℝ)) (fun _ => 1)
    (fun _ => unit_integral_eq_one) (update ![3 / 4] 0 z) 0 with hA
  have hmono : Monotone A := monotone_optimalAlloc_update (fun _ => one_pos)
    (fun _ => unit_hreg) _ 0
  have hint : ∫ z in (0 : ℝ)..3 / 4, A z = 1 / 4 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
      hmono.intervalIntegrable hmono.intervalIntegrable]
    have e1 : ∫ z in (0 : ℝ)..1 / 2, A z = ∫ z in (0 : ℝ)..1 / 2, (0 : ℝ) :=
      intervalIntegral.integral_congr fun z hz => by
        rw [uIcc_of_le (by norm_num)] at hz
        simp only [hA]
        rw [single_unit_alloc ⟨hz.1, by linarith [hz.2]⟩, ite_eq_right (not_lt.2 hz.2)]
    have e2 : ∫ z in (1 / 2 : ℝ)..3 / 4, A z = ∫ z in (1 / 2 : ℝ)..3 / 4, (1 : ℝ) :=
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun z hz => by
        rw [uIoc_of_le (by norm_num)] at hz
        simp only [hA]
        rw [single_unit_alloc ⟨by linarith [hz.1], by linarith [hz.2]⟩, ite_eq_left hz.1])
    rw [e1, e2, intervalIntegral.integral_zero, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hA34 : A (3 / 4) = 1 := by
    simp only [hA]
    rw [single_unit_alloc ⟨by norm_num, by norm_num⟩, ite_eq_left (by norm_num)]
  change myersonPayment A (3 / 4) = 1 / 2
  unfold myersonPayment
  rw [hA34, hint]
  norm_num
