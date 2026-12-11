/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Nonparametric.RankProduct
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for the rank product null distribution and its integral bounds

* Counts: for `n = 3` and `k = 2` the counts at `ρ = 0, 1, …, 10` are
  `0, 1, 3, 5, 6, 6, 8, 8, 8, 9, 9`; at the non-integer `ρ = 11/2` the count is `6`; and
  the boundary values `0` below `1` and `n ^ k` from `n ^ k` on.
* Recursion: both forms of the recursion at `n = 3`, `k = 2`, `ρ = 5`, where
  `6 = 3 + 2 + 1`.
* Null probability: under the product of two uniform laws on `{1, 2, 3}`,
  `P(r₁ r₂ ≤ 4) = 6 / 9`. The coordinates of such a product are independent and uniform, so the
  hypotheses of `measure_prod_le_of_iIndepFun` can be met, and it gives the same value.
* Bounds: the closed forms for one experiment; at `n = 3`, `k = 2`, `ρ = 3` the bounds are
  `3 log 3 - 2 ≤ 5 ≤ 3 + 3 log 3`, strictly inside `[0, 9]`; at `ρ = n ^ k = 9` both bounds
  equal `9`; for `n = 1` both bounds equal the count `1` at `ρ = 5`. With the oriented integral the
  bounds need `ρ ≥ 0`: the upper recursion is `-1` at `ρ = -1`, below the count `0`.
* The source's lower recursion, with `max 1 (ρ / n)` in place of `ρ / n`, is no lower bound:
  for `n = 2` it gives `3 / 2 > 1 = G_1(3 / 2)` at `k = 1`, and at the integer `ρ = 3` with
  `k = 2` it gives `5 / 2 + 3 log (4 / 3) > 3 = G_2(3)`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open MathlibExt.Probability.Statistics.RankProduct
open scoped ENNReal

namespace MathlibExt.Probability.Statistics.RankProduct.Test

/-! ### Counts -/

/-- For `n = 3` and `k = 2`, the counts at `ρ = 0, 1, …, 10`. -/
example : ((List.range 11).map fun m : ℕ => count 3 2 m) =
    [0, 1, 3, 5, 6, 6, 8, 8, 8, 9, 9] := by
  have h : ∀ m : ℕ, count 3 2 m =
      #{r ∈ Fintype.piFinset (fun _ : Fin 2 => Icc 1 3) | ∏ i, r i ≤ m} := fun m => by
    rw [count_of_nonneg 3 2 (Nat.cast_nonneg m), Nat.floor_natCast]
  simp only [h]
  decide

/-- A non-integer `ρ`: the rank products of `{1, 2, 3}²` at most `11/2` are `1, 2, 3, 2, 4, 3`. -/
example : count 3 2 (11 / 2) = 6 := by
  have hfloor : ⌊(11 / 2 : ℝ)⌋₊ = 5 := (Nat.floor_eq_iff (by norm_num)).2 ⟨by norm_num, by norm_num⟩
  rw [count_of_nonneg 3 2 (by norm_num), hfloor]
  decide

/-- The boundary values: `0` below `1`, and `n ^ k = 9` from `9` on. -/
example : count 3 2 (1 / 2) = 0 ∧ count 3 2 9 = 9 ∧ count 3 2 100 = 9 := by
  have h := count_null_recursion_integral_bounds 3 (by norm_num)
  exact ⟨h.2.2.1 2 _ (by norm_num), h.2.2.2.1 2 _ (by norm_num), h.2.2.2.1 2 _ (by norm_num)⟩

/-- `G_0(ρ) = Θ(ρ - 1)`. -/
example : (count 3 0 1 : ℝ) = 1 ∧ (count 3 0 (1 / 2) : ℝ) = 0 := by
  have h := (count_null_recursion_integral_bounds 3 (by norm_num)).2.1
  exact ⟨by simpa using h 1, by rw [h]; norm_num⟩

/-! ### Recursion -/

private lemma count_three_one (ρ : ℝ) (hρ : 0 ≤ ρ) :
    count 3 1 ρ = #{r ∈ Fintype.piFinset (fun _ : Fin 1 => Icc 1 3) | ∏ i, r i ≤ ⌊ρ⌋₊} :=
  count_of_nonneg 3 1 hρ

/-- Both forms of the recursion at `n = 3`, `k = 2`, `ρ = 5`: `6 = 3 + 2 + 1`. -/
example : count 3 2 5 = count 3 1 5 + count 3 1 (5 / 2) + count 3 1 (5 / 3) ∧
    count 3 2 5 = count 3 1 5 + ∑ r ∈ Icc 2 3 with ((r : ℕ) : ℝ) ≤ 5, count 3 1 (5 / r) := by
  have h := count_null_recursion_integral_bounds 3 (by norm_num)
  refine ⟨?_, h.2.2.2.2.2.1 1 5⟩
  rw [h.2.2.2.2.1 1 5]
  simp [sum_Icc_succ_top, add_assoc]

example : count 3 1 5 = 3 ∧ count 3 1 (5 / 2) = 2 ∧ count 3 1 (5 / 3) = 1 := by
  have h2 : ⌊(5 / 2 : ℝ)⌋₊ = 2 := (Nat.floor_eq_iff (by norm_num)).2 ⟨by norm_num, by norm_num⟩
  have h3 : ⌊(5 / 3 : ℝ)⌋₊ = 1 := (Nat.floor_eq_iff (by norm_num)).2 ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [count_three_one 5 (by norm_num), Nat.floor_ofNat]; decide
  · rw [count_three_one _ (by norm_num), h2]; decide
  · rw [count_three_one _ (by norm_num), h3]; decide

/-! ### Null probability -/

/-- The coordinates of the product of `k` uniform laws on `{1, …, n}` are independent and each
is uniform on `{1, …, n}`: the hypotheses of `measure_prod_le_of_iIndepFun` can be met. -/
theorem coordinates_independent_uniform (n k : ℕ) (hn : 1 ≤ n) :
    iIndepFun (fun i (ω : Fin k → ℕ) => ω i)
        (Measure.pi fun _ : Fin k => uniformOn (Set.Icc 1 n : Set ℕ)) ∧
      ∀ i, HasLaw (fun ω : Fin k → ℕ => ω i) (uniformOn (Set.Icc 1 n : Set ℕ))
        (Measure.pi fun _ : Fin k => uniformOn (Set.Icc 1 n : Set ℕ)) := by
  have : IsProbabilityMeasure (uniformOn (Set.Icc 1 n : Set ℕ)) :=
    isProbabilityMeasure_uniformOn (Set.finite_Icc 1 n) ⟨1, Set.left_mem_Icc.2 hn⟩
  refine ⟨iIndepFun_pi (X := fun _ (x : ℕ) => x) fun _ => aemeasurable_id, fun i => ?_⟩
  exact ⟨(measurable_pi_apply i).aemeasurable,
    (measurePreserving_eval (fun _ : Fin k => uniformOn (Set.Icc 1 n : Set ℕ)) i).map_eq⟩

/-- Under the product of two uniform laws on `{1, 2, 3}`, `P(r₁ r₂ ≤ 4) = G_2(4) / 9 = 6 / 9`. -/
example : (Measure.pi fun _ : Fin 2 => uniformOn (Set.Icc 1 3 : Set ℕ))
    {r | ((∏ i, r i : ℕ) : ℝ) ≤ 4} = 6 / 9 := by
  have hc : count 3 2 4 = 6 := by
    rw [count_of_nonneg 3 2 (by norm_num), Nat.floor_ofNat]
    decide
  rw [(count_null_recursion_integral_bounds 3 (by norm_num)).1 2 4, hc]
  norm_num

/-- The same value from `measure_prod_le_of_iIndepFun`, with the coordinates of the product law
as the independent uniform ranks. -/
example : (Measure.pi fun _ : Fin 2 => uniformOn (Set.Icc 1 3 : Set ℕ))
    {ω | ((∏ i, (fun i (ω : Fin 2 → ℕ) => ω i) i ω : ℕ) : ℝ) ≤ 4} = 6 / 9 := by
  have : IsProbabilityMeasure (uniformOn (Set.Icc 1 3 : Set ℕ)) :=
    isProbabilityMeasure_uniformOn (Set.finite_Icc 1 3) ⟨1, by simp⟩
  have hc : count 3 2 4 = 6 := by
    rw [count_of_nonneg 3 2 (by norm_num), Nat.floor_ofNat]
    decide
  rw [measure_prod_le_of_iIndepFun _ (by norm_num) _
    (coordinates_independent_uniform 3 2 (by norm_num)).1
    (coordinates_independent_uniform 3 2 (by norm_num)).2 4, hc]
  norm_num

/-! ### Bounds -/

/-- For one experiment the upper bound is `min ρ n` and the lower bound `min ρ n - 1`, plus `1`
once `ρ ≥ n`: with `n = 3` they are `5/2` and `3/2` at `ρ = 5/2`, around the count `2`. -/
example : upperBound 3 1 (5 / 2) = 5 / 2 ∧ lowerBound 3 1 (5 / 2) = 3 / 2 := by
  refine ⟨?_, ?_⟩
  · rw [upperBound_one 3 (by norm_num) (by norm_num)]
    norm_num
  · rw [lowerBound_one 3 (by norm_num) (by norm_num)]
    norm_num

/-- The upper bound at `n = 3`, `k = 2`, `ρ = 3`: `3 + ∫_1^3 3/r dr = 3 + 3 log 3`. -/
theorem upperBound_three_two_three : upperBound 3 2 3 = 3 + 3 * log 3 := by
  change upperBound 3 (1 + 1) 3 = _
  rw [upperBound_succ, upperBound_one 3 (by norm_num) (by norm_num)]
  have hmin : min (3 : ℝ) ((3 : ℕ) : ℝ) = 3 := by norm_num
  rw [hmin, intervalIntegral.integral_congr (g := fun r => 3 * r⁻¹) fun r hr => ?_]
  · rw [intervalIntegral.integral_const_mul, integral_inv_of_pos one_pos (by norm_num)]
    norm_num
  rw [Set.uIcc_of_le (by norm_num)] at hr
  have hr0 : 0 < r := by linarith [hr.1]
  rw [upperBound_one 3 (by norm_num) ((one_le_div hr0).2 hr.2)]
  have : 3 / r ≤ 3 := div_le_self (by norm_num) hr.1
  rw [Nat.cast_ofNat, min_eq_left this, div_eq_mul_inv]

/-- The lower bound at `n = 3`, `k = 2`, `ρ = 3`: `0 + ∫_1^3 (3/r - 1) dr = 3 log 3 - 2`. -/
theorem lowerBound_three_two_three : lowerBound 3 2 3 = 3 * log 3 - 2 := by
  change lowerBound 3 (1 + 1) 3 = _
  rw [lowerBound_succ]
  have hmin : min (3 : ℝ) ((3 : ℕ) : ℝ) = 3 := by norm_num
  have h0 : lowerBound 3 1 (3 / ((3 : ℕ) : ℝ)) = 0 := by
    rw [lowerBound_one 3 (by norm_num) (by norm_num)]
    norm_num
  rw [h0, hmin, zero_add, intervalIntegral.integral_congr_ae (g := fun r => 3 * r⁻¹ - 1)]
  · rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      integral_inv_of_pos one_pos (by norm_num)]
    · norm_num
    · have hne : ∀ x ∈ Set.uIcc (1 : ℝ) 3, id x ≠ 0 := fun x hx => by
        rw [Set.uIcc_of_le (by norm_num)] at hx
        exact ne_of_gt (lt_of_lt_of_le one_pos hx.1)
      exact (intervalIntegral.intervalIntegrable_inv hne continuousOn_id).const_mul 3
    · exact intervalIntegrable_const
  refine Filter.Eventually.of_forall fun r hr => ?_
  rw [Set.uIoc_of_le (by norm_num)] at hr
  have hr0 : 0 < r := by linarith [hr.1]
  rw [lowerBound_one 3 (by norm_num) ((one_le_div hr0).2 hr.2)]
  have hlt : 3 / r < 3 := div_lt_self (by norm_num) hr.1
  have : ¬ ((3 : ℕ) : ℝ) ≤ 3 / r := by norm_num; linarith
  rw [ite_eq_right this, Nat.cast_ofNat, min_eq_left hlt.le, zero_add, div_eq_mul_inv]

/-- Non-vacuity: at `n = 3`, `k = 2`, `ρ = 3` the bounds `3 log 3 - 2 ≈ 1.30` and
`3 + 3 log 3 ≈ 6.30` lie strictly inside `[0, 9]` and around the count `G_2(3) = 5`. -/
example : 0 < lowerBound 3 2 3 ∧ lowerBound 3 2 3 ≤ (count 3 2 3 : ℝ) ∧
    (count 3 2 3 : ℝ) = 5 ∧ (count 3 2 3 : ℝ) ≤ upperBound 3 2 3 ∧ upperBound 3 2 3 < 9 := by
  have hc : count 3 2 3 = 5 := by
    rw [count_of_nonneg 3 2 (by norm_num), Nat.floor_ofNat]
    decide
  have hb := (count_null_recursion_integral_bounds 3 (by norm_num)).2.2.2.2.2.2 2 3 (by norm_num)
  have hlog1 : 2 / 3 < log 3 := by
    have := log_lt_sub_one_of_pos (x := 1 / 3) (by norm_num) (by norm_num)
    rw [one_div, log_inv] at this
    linarith
  have hlog2 : log 3 < 2 := by
    have := log_lt_sub_one_of_pos (x := 3) (by norm_num) (by norm_num)
    linarith
  refine ⟨?_, hb.1, by exact_mod_cast hc, hb.2, ?_⟩
  · rw [lowerBound_three_two_three]
    nlinarith
  · rw [upperBound_three_two_three]
    linarith

/-- At `ρ = n ^ k = 9` both bounds equal the count `9`. -/
example : upperBound 3 2 9 = 9 ∧ lowerBound 3 2 9 = 9 := by
  have hmin : min (9 : ℝ) ((3 : ℕ) : ℝ) = 3 := by norm_num
  refine ⟨?_, ?_⟩
  · change upperBound 3 (1 + 1) 9 = _
    rw [upperBound_succ,
      upperBound_one 3 (by norm_num) (by norm_num), hmin,
      intervalIntegral.integral_congr (g := fun _ => (3 : ℝ)) fun r hr => ?_]
    · norm_num
    rw [Set.uIcc_of_le (by norm_num)] at hr
    have hr0 : 0 < r := by linarith [hr.1]
    have h3 : (3 : ℝ) ≤ 9 / r := by rw [le_div_iff₀ hr0]; linarith [hr.2]
    rw [upperBound_one 3 (by norm_num) (by linarith)]
    simp only [Nat.cast_ofNat, min_eq_right h3]
  · change lowerBound 3 (1 + 1) 9 = _
    rw [lowerBound_succ, lowerBound_one 3 (by norm_num) (by norm_num), hmin,
      intervalIntegral.integral_congr (g := fun _ => (3 : ℝ)) fun r hr => ?_]
    · norm_num
    rw [Set.uIcc_of_le (by norm_num)] at hr
    have hr0 : 0 < r := by linarith [hr.1]
    have h3 : (3 : ℝ) ≤ 9 / r := by rw [le_div_iff₀ hr0]; linarith [hr.2]
    rw [lowerBound_one 3 (by norm_num) (by linarith)]
    simp only [Nat.cast_ofNat, min_eq_right h3, ite_eq_left h3]
    norm_num

/-- One molecule: both bounds equal the count `1` at `ρ = 5`. -/
example : upperBound 1 2 5 = 1 ∧ lowerBound 1 2 5 = 1 ∧ count 1 2 5 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · change upperBound 1 (0 + 1 + 1) 5 = 1
    simp [upperBound_succ, upperBound_zero]
  · change lowerBound 1 (0 + 1 + 1) 5 = 1
    simp [lowerBound_succ, lowerBound_zero]
  · rw [count_of_nonneg 1 2 (by norm_num), Nat.floor_ofNat]
    decide

/-- With the oriented integral, the bounds need `ρ ≥ 0`: at `ρ = -1` the upper recursion is
`Θ(-2) + ∫_1^{-1} Θ(-1/r - 1) dr = -∫_{-1}^0 1 dr = -1`, below the count `0`. -/
example : upperBound 2 1 (-1) = -1 ∧ count 2 1 (-1) = 0 := by
  refine ⟨?_, count_eq_zero_of_lt_one 2 1 (by norm_num)⟩
  have hmin : min (-1 : ℝ) ((2 : ℕ) : ℝ) = -1 := by norm_num
  rw [upperBound_succ, upperBound_zero, hmin, intervalIntegral.integral_symm]
  set g : ℝ → ℝ := fun r => if r < 0 then 1 else 0 with hg
  have hanti : Antitone g := fun r r' h => by
    simp only [hg]
    split_ifs with h1 h2 <;> first | exact absurd (lt_of_le_of_lt h h1) h2 | norm_num
  have hint : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b =>
    (hanti.antitoneOn _).intervalIntegrable
  rw [intervalIntegral.integral_congr_Ioo_of_le (g := g) (by norm_num) fun r hr => ?_]
  · rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hint _ _) (hint _ _),
      intervalIntegral.integral_congr_Ioo_of_le (a := -1) (b := 0) (g := fun _ => (1 : ℝ))
        (by norm_num) fun r hr => ?_,
      intervalIntegral.integral_congr_Ioo_of_le (a := 0) (b := 1) (g := fun _ => (0 : ℝ))
        (by norm_num) fun r hr => ?_]
    · simp
    all_goals
      simp only [hg]
      split_ifs <;> linarith [hr.1, hr.2]
  simp only [upperBound_zero, hg]
  rcases lt_trichotomy r 0 with h | h | h
  · have : 1 ≤ -1 / r := by rw [le_div_iff_of_neg h]; linarith [hr.1]
    rw [ite_eq_left this, ite_eq_left h]
  · subst h
    norm_num
  · have : ¬ (1 : ℝ) ≤ -1 / r := by
      have : -1 / r < 0 := div_neg_of_neg_of_pos (by norm_num) h
      linarith
    rw [ite_eq_right this, ite_eq_right (not_lt.2 h.le)]

/-! ### The source's lower recursion -/

/-- The lower recursion as Heskes, Eisinga and Breitling state it (their Eq (3)), with
`max 1 (ρ / n)` in place of `ρ / n`. -/
noncomputable def sourceLower (n : ℕ) : ℕ → ℝ → ℝ
  | 0, ρ => if 1 ≤ ρ then 1 else 0
  | k + 1, ρ => sourceLower n k (max 1 (ρ / n)) + ∫ r in (1 : ℝ)..min ρ n, sourceLower n k (ρ / r)

/-- For one experiment the source's lower recursion is `min ρ n` for `ρ ≥ 1`. -/
theorem sourceLower_one (n : ℕ) (hn : 1 ≤ n) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    sourceLower n 1 ρ = min ρ n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  change sourceLower n 0 (max 1 (ρ / n)) + ∫ r in (1 : ℝ)..min ρ n, sourceLower n 0 (ρ / r) = _
  rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun r hr => ?_]
  · simp [sourceLower]
  rw [Set.uIcc_of_le (le_min hρ hn')] at hr
  have hr0 : 0 < r := by linarith [hr.1]
  simp only [sourceLower]
  rw [ite_eq_left ((one_le_div hr0).2 (hr.2.trans (min_le_left _ _)))]

/-- At the non-integer `ρ = 3/2` with `n = 2`, `k = 1`, the source's lower recursion gives
`3/2`, above the count `1`. -/
example : (count 2 1 (3 / 2) : ℝ) < sourceLower 2 1 (3 / 2) := by
  have hfloor : ⌊(3 / 2 : ℝ)⌋₊ = 1 := (Nat.floor_eq_iff (by norm_num)).2 ⟨by norm_num, by norm_num⟩
  have hc : count 2 1 (3 / 2) = 1 := by
    rw [count_of_nonneg 2 1 (by norm_num), hfloor]
    decide
  rw [hc, sourceLower_one 2 (by norm_num) (by norm_num)]
  norm_num

/-- At the integer `ρ = 3` with `n = 2`, `k = 2`, the source's lower recursion gives
`3/2 + ∫_1^{3/2} 2 dr + ∫_{3/2}^2 3/r dr = 5/2 + 3 log (4/3)`. -/
theorem sourceLower_two_two_three : sourceLower 2 2 3 = 5 / 2 + 3 * log (4 / 3) := by
  have hmin : min (3 : ℝ) ((2 : ℕ) : ℝ) = 2 := by norm_num
  have hmax : max (1 : ℝ) (3 / ((2 : ℕ) : ℝ)) = 3 / 2 := by norm_num
  change sourceLower 2 1 (max 1 (3 / ((2 : ℕ) : ℝ))) +
    ∫ r in (1 : ℝ)..min 3 ((2 : ℕ) : ℝ), sourceLower 2 1 (3 / r) = _
  rw [hmax, hmin, sourceLower_one 2 (by norm_num) (by norm_num)]
  have hanti : AntitoneOn (fun r : ℝ => min (3 / r) 2) (Set.Ioi 0) := fun r hr r' _ h =>
    min_le_min_right _ (div_le_div_of_nonneg_left (by norm_num) hr h)
  have hint : ∀ a b : ℝ, 0 < a → 0 < b →
      IntervalIntegrable (fun r : ℝ => min (3 / r) 2) volume a b := fun a b ha hb =>
    (hanti.mono fun x (hx : x ∈ Set.uIcc a b) =>
      lt_of_lt_of_le (lt_min ha hb) hx.1).intervalIntegrable
  rw [intervalIntegral.integral_congr (g := fun r => min (3 / r) 2) fun r hr => ?_]
  · rw [← intervalIntegral.integral_add_adjacent_intervals (a := 1) (b := 3 / 2) (c := 2)
      (hint 1 (3 / 2) one_pos (by norm_num)) (hint (3 / 2) 2 (by norm_num) (by norm_num))]
    rw [intervalIntegral.integral_congr (a := 1) (b := 3 / 2) (g := fun _ => (2 : ℝ))
        fun r hr => ?_,
      intervalIntegral.integral_congr (a := 3 / 2) (b := 2) (g := fun r => 3 * r⁻¹)
        fun r hr => ?_]
    · rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_inv_of_pos (by norm_num) (by norm_num)]
      norm_num
      ring
    · rw [Set.uIcc_of_le (by norm_num)] at hr
      have hr0 : 0 < r := by linarith [hr.1]
      have : 3 / r ≤ 2 := by rw [div_le_iff₀ hr0]; linarith [hr.1]
      rw [min_eq_left this, div_eq_mul_inv]
    · rw [Set.uIcc_of_le (by norm_num)] at hr
      have hr0 : 0 < r := by linarith [hr.1]
      have : 2 ≤ 3 / r := by rw [le_div_iff₀ hr0]; linarith [hr.2]
      simp only [min_eq_right this]
  rw [Set.uIcc_of_le (by norm_num)] at hr
  have hr0 : 0 < r := by linarith [hr.1]
  rw [sourceLower_one 2 (by norm_num) ((one_le_div hr0).2 (by linarith [hr.2]))]
  norm_num

/-- So the source's lower recursion exceeds the count `G_2(3) = 3`: the rank products of
`{1, 2}²` are `1, 2, 2, 4`. -/
example : (count 2 2 3 : ℝ) < sourceLower 2 2 3 := by
  have hc : count 2 2 3 = 3 := by
    rw [count_of_nonneg 2 2 (by norm_num), Nat.floor_ofNat]
    decide
  have hlog : 1 / 4 ≤ log (4 / 3) := by
    have := one_sub_inv_le_log_of_pos (x := 4 / 3) (by norm_num)
    norm_num at this ⊢
    linarith
  rw [hc, sourceLower_two_two_three]
  push_cast
  linarith

/-- The corrected lower recursion stays below the count there. -/
example : lowerBound 2 2 3 ≤ (count 2 2 3 : ℝ) :=
  ((count_null_recursion_integral_bounds 2 (by norm_num)).2.2.2.2.2.2 2 3 (by norm_num)).1

/-! ### Power bands of the upper bound -/

/-- An interior threshold splits at `6 / 3 = 2`, leaving both integrals nonempty. -/
example : upperBound 3 2 6 = upperBoundOnBand 3 1 1 6 +
    ((∫ r in (1 : ℝ)..2, upperBoundOnBand 3 1 1 (6 / r)) +
      ∫ r in (2 : ℝ)..3, upperBoundOnBand 3 1 0 (6 / r)) := by
  have h := upperBound_succ_eq_add_band_integrals 3 1 0 (by norm_num) (ρ := 6)
    (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- Saturation includes the exact power threshold, not just values strictly beyond it. -/
example : upperBound 2 3 8 = 8 := by
  have h := upperBound_eq_pow_of_pow_le 2 (by norm_num) 3 (ρ := 8) (by norm_num)
  norm_num at h
  exact h

/-- At the shared endpoint, the two adjacent pieces give the same value. -/
example : upperBoundOnBand 3 2 0 3 = upperBoundOnBand 3 2 1 3 := by
  have h₀ : upperBoundOnBand 3 2 0 3 = upperBound 3 2 3 :=
    upperBoundOnBand_eq (by norm_num) (by norm_num)
  have h₁ : upperBoundOnBand 3 2 1 3 = upperBound 3 2 3 :=
    upperBoundOnBand_eq (by norm_num) (by norm_num)
  exact h₀.trans h₁.symm

/-- At the lower end of the second band, the first of the two integrals vanishes. -/
example : upperBound 3 2 3 = upperBoundOnBand 3 1 1 3 +
    ∫ r in (1 : ℝ)..3, upperBoundOnBand 3 1 0 (3 / r) := by
  have h := upperBound_succ_eq_add_band_integrals 3 1 0 (by norm_num) (ρ := 3)
    (by norm_num) (by norm_num)
  norm_num [intervalIntegral.integral_same] at h
  exact h

/-- At threshold one, the bottom-band integral vanishes. -/
example : upperBound 3 2 1 = upperBound 3 1 1 := by
  have h := upperBound_succ_eq_add_bottom_band 3 1 (ρ := 1) (by norm_num) (by norm_num)
  have hb : upperBoundOnBand 3 1 0 1 = upperBound 3 1 1 :=
    upperBoundOnBand_eq (by norm_num) (by norm_num)
  simpa only [hb, intervalIntegral.integral_same, add_zero] using h

/-- Below the band `[1, 3]`, the piece evaluates the upper recursion at `1`, not at `0`. -/
example : upperBoundOnBand 3 1 0 0 = 1 := by
  convert upperBound_one 3 (by norm_num) (ρ := 1) (by norm_num) using 1 <;>
    norm_num [upperBoundOnBand, max_def, min_def]

/-- Above the band `[1, 3]`, the piece evaluates at `3`, not at the threshold `9`. -/
example : upperBoundOnBand 3 2 0 9 = upperBound 3 2 3 := by
  norm_num [upperBoundOnBand, max_def, min_def]

end MathlibExt.Probability.Statistics.RankProduct.Test
