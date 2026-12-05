/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RankedEntropyBounds
import MathlibExt.InformationTheory.RankedEntropyBoundsIthEntry
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the Shannon entropy bounds given the `i`-th largest entry

Witnesses for each clause of `entropy_bounds_of_ith_largest_entry`: the maximizing vectors of both
cases of the upper bound and the minimizing vector, the bounds for a concrete ranked vector, the
degenerate cases `i = n` and `x = 0`, the limits and the forcing of the entropy as `x → 1/i`, two
unranked vectors that break the bounds, and, for `n = 3`, the agreement of the upper bound given
the second largest entry with the lower bound given the largest one. -/

open Real Filter Topology

namespace MathlibExtTest.InformationTheory.RankedEntropyBoundsIthEntry

open MathlibExt.InformationTheory.RankedEntropyBounds

/-- `h(1/k) = log k / k`. -/
lemma negMulLog_one_div (k : ℝ) : negMulLog (1 / k) = log k / k := by
  rw [negMulLog, one_div, log_inv]; ring

/-- The upper bound, first case: for `n = 4`, `i = 2` and `x = 3/10 ≥ 1/4`, the maximizing vector
is `(3/10, 3/10, 1/5, 1/5)`, with entropy `2 * h(3/10) + 2 * h(1/5)`. -/
example (u : Fin 4 → ℝ) (hu : ∀ j, u j = if (j : ℕ) < 2 then (3 / 10 : ℝ)
      else (1 - ((2 : ℕ) : ℝ) * (3 / 10)) / ((4 : ℕ) - (2 : ℕ))) :
    (∀ j, u j = if (j : ℕ) < 2 then 3 / 10 else 1 / 5) ∧ Antitone u ∧ ∑ j, u j = 1 ∧
      u 1 = 3 / 10 ∧ ∑ j, negMulLog (u j) = 2 * negMulLog (3 / 10) + 2 * negMulLog (1 / 5) := by
  obtain ⟨-, hanti, hsum, hx, hH⟩ := (entropy_bounds_of_ith_largest_entry 4 2 le_rfl
    (by norm_num)).2.1 (3 / 10) (by norm_num) (by norm_num) u hu
  refine ⟨fun j => by rw [hu]; norm_num, hanti, hsum, hx, ?_⟩
  rw [hH]; norm_num

/-- The upper bound, second case: for `n = 4`, `i = 2` and `x = 1/10 < 1/4`, the maximizing vector
is `(7/10, 1/10, 1/10, 1/10)`, with entropy `h(7/10) + 3 * h(1/10)`. -/
example (u : Fin 4 → ℝ) (hu : ∀ j, u j = if (j : ℕ) < 2 - 1
      then (1 - ((4 : ℕ) - (2 : ℕ) + 1) * (1 / 10 : ℝ)) / ((2 : ℕ) - 1) else 1 / 10) :
    (∀ j, u j = if (j : ℕ) = 0 then 7 / 10 else 1 / 10) ∧ Antitone u ∧ ∑ j, u j = 1 ∧
      u 1 = 1 / 10 ∧ ∑ j, negMulLog (u j) = negMulLog (7 / 10) + 3 * negMulLog (1 / 10) := by
  obtain ⟨-, hanti, hsum, hx, hH⟩ := (entropy_bounds_of_ith_largest_entry 4 2 le_rfl
    (by norm_num)).2.2.1 (1 / 10) (by norm_num) (by norm_num) u hu
  refine ⟨fun j => by rw [hu]; split_ifs <;> first | omega | norm_num, hanti, hsum, hx, ?_⟩
  rw [hH]; norm_num

/-- The lower bound: for `n = 4`, `i = 3` and `x = 1/5`, the minimizing vector is
`(3/5, 1/5, 1/5, 0)`, with entropy `h(3/5) + 2 * h(1/5)`. -/
example (v : Fin 4 → ℝ) (hv : ∀ j, v j = if (j : ℕ) = 0 then 1 - ((3 : ℕ) - 1) * (1 / 5 : ℝ)
      else if (j : ℕ) < 3 then 1 / 5 else 0) :
    (∀ j, v j = if (j : ℕ) = 0 then 3 / 5 else if (j : ℕ) < 3 then 1 / 5 else 0) ∧
      Antitone v ∧ ∑ j, v j = 1 ∧ v 2 = 1 / 5 ∧
      ∑ j, negMulLog (v j) = negMulLog (3 / 5) + 2 * negMulLog (1 / 5) := by
  obtain ⟨-, hanti, hsum, hx, hH⟩ := (entropy_bounds_of_ith_largest_entry 4 3 (by norm_num)
    (by norm_num)).2.2.2.1 (1 / 5) (by norm_num) (by norm_num) v hv
  refine ⟨fun j => by rw [hv]; norm_num, hanti, hsum, hx, ?_⟩
  rw [hH]; norm_num

/-- A ranked vector of length `4`. -/
noncomputable def ranked4 : Fin 4 → ℝ := ![2 / 5, 3 / 10, 1 / 5, 1 / 10]

lemma ranked4_nonneg (j : Fin 4) : 0 ≤ ranked4 j := by
  fin_cases j <;> simp [ranked4] <;> norm_num

lemma ranked4_antitone : Antitone ranked4 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp [ranked4] at hab ⊢ <;> norm_num at hab ⊢

lemma ranked4_sum : ∑ j, ranked4 j = 1 := by
  simp [ranked4, Fin.sum_univ_succ]; norm_num

/-- The bounds for `(2/5, 3/10, 1/5, 1/10)`: given its second largest entry `3/10 ≥ 1/4`, the
first case of the upper bound applies, and given its third largest entry `1/5 < 1/4`, the second
one does. -/
example :
    negMulLog (7 / 10) + negMulLog (3 / 10) ≤ ∑ j, negMulLog (ranked4 j) ∧
      ∑ j, negMulLog (ranked4 j) ≤ 2 * negMulLog (3 / 10) + 2 * negMulLog (1 / 5) ∧
      negMulLog (3 / 5) + 2 * negMulLog (1 / 5) ≤ ∑ j, negMulLog (ranked4 j) ∧
      ∑ j, negMulLog (ranked4 j) ≤ 2 * negMulLog (3 / 10) + 2 * negMulLog (1 / 5) := by
  obtain ⟨-, -, hlo2, hhi2⟩ := (entropy_bounds_of_ith_largest_entry 4 2 le_rfl
    (by norm_num)).1 (3 / 10) ranked4 ranked4_nonneg ranked4_antitone ranked4_sum
    (by simp [ranked4])
  obtain ⟨-, -, hlo3, hhi3⟩ := (entropy_bounds_of_ith_largest_entry 4 3 (by norm_num)
    (by norm_num)).1 (1 / 5) ranked4 ranked4_nonneg ranked4_antitone ranked4_sum
    (by simp [ranked4])
  rw [ite_eq_left (by norm_num)] at hhi2
  rw [ite_eq_right (by norm_num)] at hhi3
  norm_num at hlo2 hhi2 hlo3 hhi3
  exact ⟨hlo2, hhi2, hlo3, by norm_num at hhi3 ⊢; linarith⟩

/-- The degenerate case `i = n`: for `n = i = 3` the first case of the upper bound applies only
at `x = 1/3`, where its maximizing vector is the uniform vector and its second term `0 * h(…)` is
`0`, so the bound is `3 * h(1/3) = log 3`. -/
example (u : Fin 3 → ℝ) (hu : ∀ j, u j = if (j : ℕ) < 3 then (1 / 3 : ℝ)
      else (1 - ((3 : ℕ) : ℝ) * (1 / 3)) / ((3 : ℕ) - (3 : ℕ))) :
    (∀ j, u j = 1 / 3) ∧ ∑ j, u j = 1 ∧ ∑ j, negMulLog (u j) = log 3 := by
  obtain ⟨-, -, hsum, -, hH⟩ := (entropy_bounds_of_ith_largest_entry 3 3 (by norm_num)
    le_rfl).2.1 (1 / 3) (by norm_num) (by norm_num) u hu
  refine ⟨fun j => by rw [hu, ite_eq_left j.isLt], hsum, ?_⟩
  rw [hH, sub_self, zero_mul, add_zero, Nat.cast_ofNat, negMulLog_one_div]
  field_simp

/-- The case `x = 0`: for `n = 4` and `i = 3`, the bounds are `0`, attained at `(1, 0, 0, 0)`, and
`2 * h(1/2) = log 2`, attained at `(1/2, 1/2, 0, 0)`. -/
example (u v : Fin 4 → ℝ)
    (hu : ∀ j, u j = if (j : ℕ) < 3 - 1
      then (1 - ((4 : ℕ) - (3 : ℕ) + 1) * (0 : ℝ)) / ((3 : ℕ) - 1) else 0)
    (hv : ∀ j, v j = if (j : ℕ) = 0 then 1 - ((3 : ℕ) - 1) * (0 : ℝ)
      else if (j : ℕ) < 3 then 0 else 0) :
    ∑ j, negMulLog (u j) = log 2 ∧ ∑ j, negMulLog (v j) = 0 := by
  have hT := entropy_bounds_of_ith_largest_entry 4 3 (by norm_num) (by norm_num)
  obtain ⟨-, -, -, -, hu'⟩ := hT.2.2.1 0 le_rfl (by norm_num) u hu
  obtain ⟨-, -, -, -, hv'⟩ := hT.2.2.2.1 0 le_rfl (by norm_num) v hv
  rw [hu', hv']
  norm_num
  rw [negMulLog_one_div]
  ring

/-- The limits are not vacuous: `𝓝[<] (1/2)` is a proper filter, so for `n = 3` and `i = 2` some
`x < 1/2` has the lower bound within `1/10` of `log 2`. -/
example : ∃ x : ℝ, x < 1 / 2 ∧
    |negMulLog (1 - (2 - 1) * x) + (2 - 1) * negMulLog x - log 2| < 1 / 10 := by
  have h := (entropy_bounds_of_ith_largest_entry 3 2 le_rfl (by norm_num)).2.2.2.2.2.1
  simp only [Nat.cast_ofNat] at h
  obtain ⟨x, hx, hlt⟩ := ((h.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 10))).and
    self_mem_nhdsWithin).exists
  exact ⟨x, hlt, by simpa [Real.dist_eq] using hx⟩

/-- The forcing clause applies to `(1/2, 1/2, 0)`, whose second largest entry is `1/2`, so its
entropy is within every `ε > 0` of `log 2`. -/
example : ∀ ε > 0,
    |∑ j : Fin 3, negMulLog (![1 / 2, 1 / 2, 0] j : ℝ) - log 2| < ε := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := (entropy_bounds_of_ith_largest_entry 3 2 le_rfl (by norm_num)).2.2.2.2.2.2
    ε hε
  refine h _ (fun j => by fin_cases j <;> norm_num) (fun a b hab => ?_) (by
    simp [Fin.sum_univ_succ]; norm_num) (by simp; linarith)
  fin_cases a <;> fin_cases b <;> simp at hab ⊢

/-- The upper bound needs the ranking: `(1/2, 0, 1/2)` has second entry `0`, but its entropy
`log 2` exceeds the upper bound `h(1) = 0` for `n = 3`, `i = 2` and `x = 0`. -/
example : ¬ (∑ j : Fin 3, negMulLog (![1 / 2, 0, 1 / 2] j : ℝ) ≤
    ((2 : ℕ) - 1) * negMulLog ((1 - ((3 : ℕ) - (2 : ℕ) + 1) * 0) / ((2 : ℕ) - 1)) +
      ((3 : ℕ) - (2 : ℕ) + 1) * negMulLog 0) := by
  have : 0 < log 2 := log_pos (by norm_num)
  simp [Fin.sum_univ_succ]
  norm_num
  rw [negMulLog_one_div]
  linarith

/-- The lower bound needs the ranking: `(2/3, 0, 1/3)` has third entry `1/3`, but its entropy, the
binary entropy of `1/3`, is at most `log 2`, below the lower bound `3 * h(1/3) = log 3` for `n = 3`,
`i = 3` and `x = 1/3`. -/
example : ¬ (negMulLog (1 - ((3 : ℕ) - 1) * (1 / 3)) + ((3 : ℕ) - 1) * negMulLog (1 / 3) ≤
    ∑ j : Fin 3, negMulLog (![2 / 3, 0, 1 / 3] j : ℝ)) := by
  have hsum : ∑ j : Fin 3, negMulLog (![2 / 3, 0, 1 / 3] j : ℝ) = binEntropy (1 / 3) := by
    simp [Fin.sum_univ_succ, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    norm_num
    ring
  have hlow : negMulLog (1 - ((3 : ℕ) - 1) * (1 / 3 : ℝ)) + ((3 : ℕ) - 1) * negMulLog (1 / 3) =
      log 3 := by
    rw [show (1 : ℝ) - ((3 : ℕ) - 1) * (1 / 3) = 1 / 3 by norm_num, negMulLog_one_div]
    norm_num
    ring
  rw [hsum, hlow, not_le]
  calc binEntropy (1 / 3) ≤ log 2 := binEntropy_le_log_two
    _ < log 3 := log_lt_log (by norm_num) (by norm_num)

/-- For `n = 3`, on `[1/3, 1/2]` the upper bound given the second largest entry, which is in its
first case there, agrees with the lower bound `H_min` given the largest entry, the bound of
`entropy_bounds_of_largest_entry`: both are `2 * h(x) + h(1 - 2 * x)`, the entropy of
`(x, x, 1 - 2 * x)`. -/
example (x : ℝ) (hx1 : 1 / 3 ≤ x) (hx2 : x ≤ 1 / 2) :
    ((2 : ℕ) : ℝ) * negMulLog x + ((3 : ℕ) - (2 : ℕ)) * negMulLog ((1 - (2 : ℕ) * x) / ((3 : ℕ) - (2 : ℕ))) =
      (⌈1 / x⌉ - 1) * negMulLog x + negMulLog (1 - (⌈1 / x⌉ - 1) * x) := by
  have hK := (entropy_bounds_of_largest_entry 3).2.2.2.2.2
  rcases hx2.lt_or_eq with hlt | rfl
  · rw [hK 3 x (by push_cast; linarith) (by push_cast; linarith)]
    push_cast
    ring_nf
  · rw [hK 2 (1 / 2) (by norm_num) (by norm_num)]
    norm_num
    ring

end MathlibExtTest.InformationTheory.RankedEntropyBoundsIthEntry
