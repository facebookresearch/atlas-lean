/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RankedEntropyBounds
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.NormNum

/-! # Tests for the Shannon entropy bounds given the largest entry

The two ten-species communities of Morrison and Rosenberg (2023): `A = (1/2, 123/250, 1/1000, …)`
and `B = (17/20, 1/60, …, 1/60)`. Both satisfy the hypotheses; `B` is the maximizing vector for
`M = 17/20`. The minimizing vector for `M = 3/10` is `(3/10, 3/10, 3/10, 1/10, 0, …)`. -/

open Real

namespace MathlibExtTest.InformationTheory.RankedEntropyBounds

open MathlibExt.InformationTheory.RankedEntropyBounds

/-- Community `A`: one species at `1/2`, one at `123/250` and eight at `1/1000`. -/
noncomputable def communityA (i : Fin 10) : ℝ :=
  if (i : ℕ) = 0 then 1 / 2 else if (i : ℕ) = 1 then 123 / 250 else 1 / 1000

lemma communityA_nonneg (i : Fin 10) : 0 ≤ communityA i := by
  unfold communityA; split_ifs <;> norm_num

lemma communityA_antitone : Antitone communityA := by
  intro i j hij
  have h : (i : ℕ) ≤ j := hij
  unfold communityA
  split_ifs <;> first | omega | norm_num

lemma communityA_sum : ∑ i, communityA i = 1 := by
  simp only [communityA, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num

/-- `h(1/k) = log k / k`. -/
lemma negMulLog_one_div (k : ℝ) : negMulLog (1 / k) = log k / k := by
  rw [negMulLog, one_div, log_inv]; ring

/-- The lower bound for the largest frequency `1/2` is `log 2`. -/
lemma lowerBound_half :
    (⌈1 / (1 / 2 : ℝ)⌉ - 1) * negMulLog (1 / 2) + negMulLog (1 - (⌈1 / (1 / 2 : ℝ)⌉ - 1) * (1 / 2))
      = log 2 := by
  have h : ⌈1 / (1 / 2 : ℝ)⌉ = 2 := by rw [Int.ceil_eq_iff]; norm_num
  rw [h, show ((2 : ℤ) : ℝ) - 1 = 1 by norm_num, one_mul,
    show (1 : ℝ) - 1 * (1 / 2) = 1 / 2 by norm_num, negMulLog_one_div]
  ring

/-- Community `A` meets the hypotheses, so `log 2 ≤ H(A) ≤ H_max(1/2, 10)`. -/
example : log 2 ≤ ∑ i, negMulLog (communityA i) ∧
    ∑ i, negMulLog (communityA i) ≤
      negMulLog (1 / 2) + (10 - 1) * negMulLog ((1 - 1 / 2) / (10 - 1)) := by
  obtain ⟨-, -, hlo, hhi⟩ := (entropy_bounds_of_largest_entry 10).1 communityA
    communityA_nonneg communityA_antitone communityA_sum
  have h0 : communityA 0 = 1 / 2 := by norm_num [communityA]
  rw [h0, lowerBound_half] at hlo
  rw [h0] at hhi
  exact ⟨hlo, by exact_mod_cast hhi⟩

/-- Community `B` is the maximizing vector `p*` for `M = 17/20` and `n = 10`, so its entropy is
`H_max(17/20, 10) = h(17/20) + 9 * h(1/60)`. -/
example : ∑ i : Fin 10, negMulLog (if (i : ℕ) = 0 then (17 / 20 : ℝ) else 1 / 60) =
    negMulLog (17 / 20) + 9 * negMulLog (1 / 60) := by
  have h := ((entropy_bounds_of_largest_entry 10).2.1 (17 / 20) (by norm_num) (by norm_num)
    (fun i : Fin 10 => if (i : ℕ) = 0 then (17 / 20 : ℝ) else 1 / 60)
    (fun i => by split_ifs <;> norm_num)).2.2.2.2
  rw [h]
  norm_num

/-- `⌈1 / (3/10)⌉ = 4`. -/
lemma ceil_inv_three_tenths : ⌈1 / (3 / 10 : ℝ)⌉ = 4 := by
  rw [Int.ceil_eq_iff]; norm_num

/-- For `M = 3/10` and `n = 10` the minimizing vector `p**` has `⌈10/3⌉ - 1 = 3` entries
`3/10`, then `1/10`, then zeros, and its entropy is `3 * h(3/10) + h(1/10)`. -/
example (g : Fin 10 → ℝ)
    (hg : ∀ i, g i = if ((i : ℕ) : ℤ) + 1 < ⌈1 / (3 / 10 : ℝ)⌉ then (3 / 10 : ℝ)
      else if ((i : ℕ) : ℤ) + 1 = ⌈1 / (3 / 10 : ℝ)⌉ then
        1 - (⌈1 / (3 / 10 : ℝ)⌉ - 1) * (3 / 10 : ℝ) else 0) :
    (∀ i, g i = if (i : ℕ) < 3 then 3 / 10 else if (i : ℕ) = 3 then 1 / 10 else 0) ∧
      ∑ i, negMulLog (g i) = 3 * negMulLog (3 / 10) + negMulLog (1 / 10) := by
  obtain ⟨-, -, -, -, hH, -⟩ := (entropy_bounds_of_largest_entry 10).2.2.1 (3 / 10)
    (by norm_num) (by norm_num) g hg
  rw [ceil_inv_three_tenths] at hg hH
  refine ⟨fun i => ?_, ?_⟩
  · rw [hg i]
    split_ifs <;> first | omega | norm_num
  · rw [hH]; norm_num

/-- For `n = 1` the only ranked vector is `(1)`, and both bounds are `0`, the term
`(n - 1) * h ((1 - M) / (n - 1))` of the upper bound being `0`: they pin its entropy at `0`. -/
example (p : Fin 1 → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    ∑ i, negMulLog (p i) = 0 := by
  obtain ⟨-, -, hlo, hhi⟩ := (entropy_bounds_of_largest_entry 1).1 p hp
    (fun i j _ => by rw [Subsingleton.elim i j]) hsum
  have h1 : p 0 = 1 := by simpa using hsum
  rw [h1] at hlo hhi
  norm_num at hlo hhi
  rw [Fin.sum_univ_one]
  linarith

/-- The piecewise form at `K = 4` and `M = 3/10`, where `3 * (3/10) < 1 ≤ 4 * (3/10)`. -/
example : (⌈1 / (3 / 10 : ℝ)⌉ - 1) * negMulLog (3 / 10) +
    negMulLog (1 - (⌈1 / (3 / 10 : ℝ)⌉ - 1) * (3 / 10)) =
      ((4 : ℕ) - 1) * negMulLog (3 / 10) + negMulLog (1 - ((4 : ℕ) - 1) * (3 / 10)) :=
  (entropy_bounds_of_largest_entry 1).2.2.2.2.2 4 (3 / 10) (by norm_num) (by norm_num)

/-- The lower bound needs the ranking: `(1/10, 9/10)` has first entry `1/10`, and its entropy,
the binary entropy of `1/10`, is at most `log 2`, below `H_min(1/10) = log 10`. -/
example : ¬ ((⌈1 / (1 / 10 : ℝ)⌉ - 1) * negMulLog (1 / 10) +
    negMulLog (1 - (⌈1 / (1 / 10 : ℝ)⌉ - 1) * (1 / 10)) ≤
      negMulLog (1 / 10) + negMulLog (9 / 10)) := by
  have hc : ⌈1 / (1 / 10 : ℝ)⌉ = 10 := by rw [Int.ceil_eq_iff]; norm_num
  have hlow : (⌈1 / (1 / 10 : ℝ)⌉ - 1) * negMulLog (1 / 10) +
      negMulLog (1 - (⌈1 / (1 / 10 : ℝ)⌉ - 1) * (1 / 10)) = log 10 := by
    rw [hc, show ((10 : ℤ) : ℝ) - 1 = 9 by norm_num,
      show (1 : ℝ) - 9 * (1 / 10) = 1 / 10 by norm_num, negMulLog_one_div]
    ring
  have hbin : negMulLog (1 / 10) + negMulLog (9 / 10) = binEntropy (1 / 10) := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]; norm_num
  rw [hlow, hbin, not_le]
  calc binEntropy (1 / 10) ≤ log 2 := binEntropy_le_log_two
    _ < log 10 := log_lt_log (by norm_num) (by norm_num)

end MathlibExtTest.InformationTheory.RankedEntropyBounds
