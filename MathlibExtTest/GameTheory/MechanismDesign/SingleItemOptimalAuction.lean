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

/-! ## Positive lower endpoints: one uniform bidder on `[2, 3]`

The uniform law on `[2, 3]` has virtual value `2 t - 3`, which is `1 > 0` at the lowest type
`2`. The score `scoreIcc` is `min 0 1 = 0` below `2`, so the bidder wins exactly at reports
`z ≥ 2`, and Myerson's payment `t - ∫₀^t 1[z ≥ 2] dz` is `2` at every report `t ∈ [2, 3]`: the
lowest type wins and pays `2`, and the expected revenue is `∫₂³ (2t - 3) dt = 2`. -/

theorem lower_integral_eq_one : ∫ _ in (2 : ℝ)..3, (1 : ℝ) = 1 := by
  rw [intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-- The uniform law on `[2, 3]` has virtual value `2 t - 3`. -/
theorem virtualValue_lower (t : ℝ) :
    virtualValue (fun _ => (1 : ℝ)) 2 3 lower_integral_eq_one t = 2 * t - 3 := by
  unfold virtualValue
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem lower_hreg :
    MonotoneOn (virtualValue (fun _ => (1 : ℝ)) 2 3 lower_integral_eq_one) (Icc 2 3) :=
  fun s _ t _ hst => by rw [virtualValue_lower, virtualValue_lower]; linarith

theorem lower_score_of_lt {n : ℕ} (j : Fin n) {z : ℝ} (hz : z < 2) :
    scoreIcc (fun _ : Fin n => fun _ => (1 : ℝ)) (fun _ => 2) (fun _ => 3)
      (fun _ => lower_integral_eq_one) j z = 0 := by
  rw [scoreIcc, ite_eq_left hz, virtualValue_lower]
  norm_num

theorem one_le_lower_score {n : ℕ} (j : Fin n) {z : ℝ} (hz : 2 ≤ z) :
    1 ≤ scoreIcc (fun _ : Fin n => fun _ => (1 : ℝ)) (fun _ => 2) (fun _ => 3)
      (fun _ => lower_integral_eq_one) j z := by
  rw [scoreIcc, ite_eq_right (not_lt.2 hz), virtualValue_lower]
  linarith [le_max_left (2 : ℝ) (min 3 z)]

theorem lower_alloc (τ : Fin 1 → ℝ) (z : ℝ) :
    optimalAllocIcc (fun _ : Fin 1 => fun _ => (1 : ℝ)) (fun _ => 2) (fun _ => 3)
      (fun _ => lower_integral_eq_one) (update τ 0 z) 0 = if 2 ≤ z then 1 else 0 := by
  show scoreWinAlloc _ 0 = _
  split_ifs with h
  · refine scoreWinAlloc_of_isScoreWinner ⟨?_, fun j => by rw [Subsingleton.elim j 0],
      fun j hj => absurd hj (Fin.not_lt_zero j)⟩
    simp only [update_self]
    linarith [one_le_lower_score (n := 1) 0 h]
  · refine scoreWinAlloc_of_not_isScoreWinner fun hw => ?_
    have h0 := hw.1
    simp only [update_self] at h0
    rw [lower_score_of_lt 0 (not_le.1 h)] at h0
    exact lt_irrefl 0 h0

/-- The lowest type `2` wins. -/
example : optimalAllocIcc (fun _ : Fin 1 => fun _ => (1 : ℝ)) (fun _ => 2) (fun _ => 3)
    (fun _ => lower_integral_eq_one) (fun _ => 2) 0 = 1 := by
  have := lower_alloc (fun _ => 2) 2
  rwa [update_eq_self, ite_eq_left le_rfl] at this

/-- Every report in `[2, 3]` pays `2`; in particular the lowest type pays `2`. -/
theorem lower_pay {τ : Fin 1 → ℝ} (hτ : τ 0 ∈ Icc (2 : ℝ) 3) :
    optimalPayIcc (fun _ : Fin 1 => fun _ => (1 : ℝ)) (fun _ => 2) (fun _ => 3)
      (fun _ => lower_integral_eq_one) τ 0 = 2 := by
  set A : ℝ → ℝ := fun z => optimalAllocIcc (fun _ : Fin 1 => fun _ => (1 : ℝ)) (fun _ => 2)
    (fun _ => 3) (fun _ => lower_integral_eq_one) (update τ 0 z) 0 with hA
  have hAz : ∀ z, A z = if 2 ≤ z then 1 else 0 := fun z => lower_alloc τ z
  have hmono : Monotone A :=
    monotone_scoreAlloc_update (monotone_scoreIcc (fun _ => by norm_num) fun _ => lower_hreg) τ 0
  have hint : ∫ z in (0 : ℝ)..τ 0, A z = τ 0 - 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 2)
      hmono.intervalIntegrable hmono.intervalIntegrable]
    have e1 : ∫ z in (0 : ℝ)..2, A z = ∫ z in (0 : ℝ)..2, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume 2] with z hz2 hz
      rw [uIoc_of_le (by norm_num)] at hz
      rw [hAz, ite_eq_right (not_le.2 (lt_of_le_of_ne hz.2 hz2))]
    have e2 : ∫ z in (2 : ℝ)..τ 0, A z = ∫ z in (2 : ℝ)..τ 0, (1 : ℝ) :=
      intervalIntegral.integral_congr fun z hz => by
        rw [uIcc_of_le hτ.1] at hz
        rw [hAz, ite_eq_left hz.1]
    rw [e1, e2, intervalIntegral.integral_zero, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hAt : A (τ 0) = 1 := by rw [hAz, ite_eq_left hτ.1]
  change myersonPayment A (τ 0) = 2
  unfold myersonPayment
  rw [hAt, hint]
  ring

/-- Revenue control: the expected revenue is `2`. -/
example : ∫ t, ∑ i, optimalPayIcc (fun _ : Fin 1 => fun _ => (1 : ℝ)) (fun _ => 2) (fun _ => 3)
      (fun _ => lower_integral_eq_one) t i
      ∂(Measure.pi (valueLaw (fun _ : Fin 1 => fun _ => (1 : ℝ)) (fun _ => 2) (fun _ => 3))) =
    2 := by
  have : ∀ j, IsProbabilityMeasure
      (valueLaw (fun _ : Fin 1 => fun _ => (1 : ℝ)) (fun _ => 2) (fun _ => 3) j) := fun _ =>
    isProbabilityMeasure_valueLaw (by norm_num) continuousOn_const (fun _ _ => one_pos)
      lower_integral_eq_one
  have h0 : ∀ᵐ s ∂(valueLaw (fun _ : Fin 1 => fun _ => (1 : ℝ)) (fun _ => 2) (fun _ => 3) 0),
      s ∈ Icc (2 : ℝ) 3 :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Icc)
  rw [integral_congr_ae (g := fun _ => (2 : ℝ)) ?_]
  · simp
  filter_upwards [(Measure.tendsto_eval_ae_ae (i := (0 : Fin 1))).eventually h0] with t ht
  rw [Fin.sum_univ_one]
  exact lower_pay ht

/-- The optimality theorem on `[2, 3]` applies to every admissible mechanism. -/
example (n : ℕ) {p x : (Fin n → ℝ) → Fin n → ℝ}
    (hadm : IsFeasibleBICIRIcc (fun _ : Fin n => fun _ => (1 : ℝ)) (fun _ => 2) (fun _ => 3) p x) :
    ∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw (fun _ : Fin n => fun _ => (1 : ℝ)) (fun _ => 2)
      (fun _ => 3))) ≤
    ∫ t, ∑ i, optimalPayIcc (fun _ => fun _ => 1) (fun _ => 2) (fun _ => 3)
      (fun _ => lower_integral_eq_one) t i
      ∂(Measure.pi (valueLaw (fun _ : Fin n => fun _ => (1 : ℝ)) (fun _ => 2) (fun _ => 3))) :=
  integral_sum_pay_le_optimalIcc (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => continuousOn_const) (fun _ _ _ => one_pos) (fun _ => lower_hreg) hadm

/-! ## False boundary control: clamping without the nonpositive extension

The naive score `φ(max 2 (min 3 z))`, the virtual value of the report clamped to `[2, 3]` with
no nonpositive extension below `2`, is at least `1` at every report. The bidder then wins at
every report, and the zero-based Myerson payment at every report `t` is `t - ∫₀^t 1 = 0`:
the lowest type pays `0` instead of `2`, and the expected revenue is `0` instead of `2`. -/

noncomputable def naiveLowerScore : Fin 1 → ℝ → ℝ :=
  fun _ z => virtualValue (fun _ => (1 : ℝ)) 2 3 lower_integral_eq_one (max 2 (min 3 z))

example (t : ℝ) : scorePay naiveLowerScore (fun _ => t) 0 = 0 := by
  have hA : ∀ z, scoreAlloc naiveLowerScore (update (fun _ => t) 0 z) 0 = 1 := fun z =>
    scoreWinAlloc_of_isScoreWinner ⟨by
      simp only [update_self, naiveLowerScore, virtualValue_lower]
      linarith [le_max_left (2 : ℝ) (min 3 z)],
      fun j => by rw [Subsingleton.elim j 0], fun j hj => absurd hj (Fin.not_lt_zero j)⟩
  change myersonPayment (fun z => scoreAlloc naiveLowerScore (update (fun _ => t) 0 z) 0) t = 0
  unfold myersonPayment
  simp only [hA, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-! ## Heterogeneous positive lower endpoints

Bidder `0` is uniform on `[2, 3]` (virtual value `2 t - 3`), bidder `1` uniform on `[1, 4]`
(virtual value `2 t - 4`). At reports `(2, 2)` the scores are `1` and `0`: bidder `0` wins at
its lowest type. Against bidder `0`'s report `2` (score `1`), bidder `1` wins exactly at reports
above `5/2`, because the tie at score `1` goes to the least index; at report `7/2` it pays
`7/2 - ∫₀^{7/2} 1[z > 5/2] dz = 5/2`. -/

def lowA : Fin 2 → ℝ := ![2, 1]

def lowB : Fin 2 → ℝ := ![3, 4]

noncomputable def lowF : Fin 2 → ℝ → ℝ := fun i _ => 1 / (lowB i - lowA i)

theorem lowA_nonneg (i : Fin 2) : 0 ≤ lowA i := by
  fin_cases i <;> norm_num [lowA]

theorem lowA_lt (i : Fin 2) : lowA i < lowB i := by
  fin_cases i <;> norm_num [lowA, lowB]

theorem lowF_one (i : Fin 2) : ∫ t in lowA i..lowB i, lowF i t = 1 := by
  simp only [lowF]
  rw [intervalIntegral.integral_const, smul_eq_mul,
    mul_one_div_cancel (sub_pos.2 (lowA_lt i)).ne']

theorem lowF_pos (i : Fin 2) : ∀ t ∈ Icc (lowA i) (lowB i), 0 < lowF i t :=
  fun _ _ => one_div_pos.2 (sub_pos.2 (lowA_lt i))

/-- The uniform law on `[lowA i, lowB i]` has virtual value `2 t - lowB i`. -/
theorem low_virtualValue (i : Fin 2) (t : ℝ) :
    virtualValue (lowF i) (lowA i) (lowB i) (lowF_one i) t = 2 * t - lowB i := by
  have hne := (sub_pos.2 (lowA_lt i)).ne'
  unfold virtualValue
  simp only [lowF]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

theorem low_hreg (i : Fin 2) :
    MonotoneOn (virtualValue (lowF i) (lowA i) (lowB i) (lowF_one i)) (Icc (lowA i) (lowB i)) :=
  fun s _ t _ hst => by rw [low_virtualValue, low_virtualValue]; linarith

theorem low_score (i : Fin 2) {z : ℝ} (hz : z ∈ Icc (lowA i) (lowB i)) :
    scoreIcc lowF lowA lowB lowF_one i z = 2 * z - lowB i :=
  (scoreIcc_of_mem i hz).trans (low_virtualValue i z)

/-- At reports `(2, 2)` bidder `0` wins at its lowest type. -/
example : optimalAllocIcc lowF lowA lowB lowF_one ![2, 2] 0 = 1 := by
  have s0 : scoreIcc lowF lowA lowB lowF_one 0 2 = 1 := by
    rw [low_score 0 (by norm_num [lowA, lowB])]; norm_num [lowB]
  have s1 : scoreIcc lowF lowA lowB lowF_one 1 2 = 0 := by
    rw [low_score 1 (by norm_num [lowA, lowB])]; norm_num [lowB]
  have e : (fun j => scoreIcc lowF lowA lowB lowF_one j ((![2, 2] : Fin 2 → ℝ) j)) = ![1, 0] := by
    funext j
    fin_cases j
    · exact s0
    · exact s1
  change scoreWinAlloc _ 0 = 1
  rw [e]
  exact scoreWinAlloc_of_isScoreWinner ⟨by norm_num, fun j => by fin_cases j <;> norm_num,
    fun j hj => absurd hj (Fin.not_lt_zero j)⟩

theorem low_alloc_one {z : ℝ} (hz : z ≤ 4) :
    optimalAllocIcc lowF lowA lowB lowF_one (update ![2, 7 / 2] 1 z) 1 =
      if 5 / 2 < z then 1 else 0 := by
  have s0 : scoreIcc lowF lowA lowB lowF_one 0 2 = 1 := by
    rw [low_score 0 (by norm_num [lowA, lowB])]; norm_num [lowB]
  have e : (fun j => scoreIcc lowF lowA lowB lowF_one j
      ((update (![2, 7 / 2] : Fin 2 → ℝ) 1 z) j)) = ![1, scoreIcc lowF lowA lowB lowF_one 1 z] := by
    funext j
    fin_cases j
    · exact s0
    · simp
  show scoreWinAlloc _ 1 = _
  rw [e]
  split_ifs with h
  · have hs : scoreIcc lowF lowA lowB lowF_one 1 z = 2 * z - 4 := by
      rw [low_score 1 ⟨by norm_num [lowA]; linarith, by norm_num [lowB]; linarith⟩]
      norm_num [lowB]
    refine scoreWinAlloc_of_isScoreWinner ⟨?_, fun j => ?_, fun j hj => ?_⟩
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hs]; linarith
    · fin_cases j <;> simp [hs]
      linarith
    · fin_cases j
      · simp [hs]; linarith
      · exact absurd hj (lt_irrefl _)
  · refine scoreWinAlloc_of_not_isScoreWinner fun hw => ?_
    rcases lt_or_ge z 1 with h1 | h1
    · have hs : scoreIcc lowF lowA lowB lowF_one 1 z = -2 := by
        rw [scoreIcc, ite_eq_left (by simpa [lowA] using h1), low_virtualValue]
        norm_num [lowA, lowB]
      have h0 := hw.1
      simp [hs] at h0
      linarith
    · have hs : scoreIcc lowF lowA lowB lowF_one 1 z = 2 * z - 4 := by
        rw [low_score 1 ⟨by norm_num [lowA]; linarith, by norm_num [lowB]; linarith⟩]
        norm_num [lowB]
      have h0 := hw.2.2 0 (by decide)
      simp [hs] at h0
      linarith

/-- Bidder `1` pays `5/2` at reports `(2, 7/2)`. -/
example : optimalPayIcc lowF lowA lowB lowF_one ![2, 7 / 2] 1 = 5 / 2 := by
  set A : ℝ → ℝ := fun z => optimalAllocIcc lowF lowA lowB lowF_one (update ![2, 7 / 2] 1 z) 1
    with hA
  have hmono : Monotone A :=
    monotone_scoreAlloc_update (monotone_scoreIcc lowA_lt low_hreg) _ 1
  have hint : ∫ z in (0 : ℝ)..7 / 2, A z = 1 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 5 / 2)
      hmono.intervalIntegrable hmono.intervalIntegrable]
    have e1 : ∫ z in (0 : ℝ)..5 / 2, A z = ∫ z in (0 : ℝ)..5 / 2, (0 : ℝ) :=
      intervalIntegral.integral_congr fun z hz => by
        rw [uIcc_of_le (by norm_num)] at hz
        simp only [hA]
        rw [low_alloc_one (by linarith [hz.2]), ite_eq_right (not_lt.2 hz.2)]
    have e2 : ∫ z in (5 / 2 : ℝ)..7 / 2, A z = ∫ z in (5 / 2 : ℝ)..7 / 2, (1 : ℝ) :=
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun z hz => by
        rw [uIoc_of_le (by norm_num)] at hz
        simp only [hA]
        rw [low_alloc_one (by linarith [hz.2]), ite_eq_left hz.1])
    rw [e1, e2, intervalIntegral.integral_zero, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hA72 : A (7 / 2) = 1 := by
    simp only [hA]
    rw [low_alloc_one (by norm_num), ite_eq_left (by norm_num)]
  change myersonPayment A (7 / 2) = 5 / 2
  unfold myersonPayment
  rw [hA72, hint]
  norm_num

/-- The heterogeneous virtual-score auction is admissible, and the optimality theorem applies
to every admissible mechanism. -/
example : IsFeasibleBICIRIcc lowF lowA lowB (optimalAllocIcc lowF lowA lowB lowF_one)
    (optimalPayIcc lowF lowA lowB lowF_one) :=
  isFeasibleBICIRIcc_optimalIcc lowA_nonneg lowA_lt (fun _ => continuousOn_const) lowF_pos
    low_hreg

example {p x : (Fin 2 → ℝ) → Fin 2 → ℝ} (hadm : IsFeasibleBICIRIcc lowF lowA lowB p x) :
    ∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw lowF lowA lowB)) ≤
      ∫ t, ∑ i, optimalPayIcc lowF lowA lowB lowF_one t i ∂(Measure.pi (valueLaw lowF lowA lowB)) :=
  integral_sum_pay_le_optimalIcc lowA_nonneg lowA_lt (fun _ => continuousOn_const) lowF_pos
    low_hreg hadm

/-- With lower endpoints `0`, the positive-endpoint auction is the virtual-score auction. -/
example (n : ℕ) : optimalAllocIcc (fun _ : Fin n => fun _ => (1 : ℝ)) (fun _ => 0) (fun _ => 1)
      (fun _ => unit_integral_eq_one) =
    optimalAlloc (fun _ => fun _ => 1) (fun _ => 1) (fun _ => unit_integral_eq_one) :=
  optimalAllocIcc_zero (fun _ => one_pos) (fun _ _ _ => one_pos)
