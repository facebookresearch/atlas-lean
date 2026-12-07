/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Adapted from the following development:
- FormalizedPapers/NumberTheory/Apery1978/ZetaThreeIrrationality/Recurrence.lean
-/
module

public import MathlibExt.NumberTheory.Apery.Sequences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import all MathlibExt.NumberTheory.Apery.Sequences

/-!
# The Apéry U-certificate

The telescoping certificate for the first sequence.
-/

-- The recurrence proof uses this module via `import all`.
set_option linter.privateModule false

namespace Apery

namespace Internal

/-- Apéry's U-certificate. -/
noncomputable def uCertificate (n k : ℕ) : ℝ :=
  4 * (2 * (n : ℝ) + 1) * ((k : ℝ) * (2 * (k : ℝ) + 1) - (2 * (n : ℝ) + 1) ^ 2)
    * binomialSummand n k


/-- `C(n+1,k)·(n+1−k) = C(n,k)·(n+1)`. -/
private theorem ratio_up_left (n k : ℕ) :
    (n + 1).choose k * (n + 1 - k) = n.choose k * (n + 1) :=
  (Nat.choose_mul_succ_eq n k).symm

/-- `C(n+k+1,k)·(n+1) = C(n+k,k)·(n+k+1)`. -/
private theorem ratio_up_right (n k : ℕ) :
    (n + k + 1).choose k * (n + 1) = (n + k).choose k * (n + k + 1) := by
  have h := Nat.choose_mul_succ_eq (n + k) k
  have hsub : n + k + 1 - k = n + 1 := by omega
  rw [hsub] at h
  exact h.symm

/-- `C(n,k)·(n−k) = C(n−1,k)·n` for `n ≥ 1`. -/
private theorem ratio_down_left {n k : ℕ} (hn : 1 ≤ n) :
    n.choose k * (n - k) = (n - 1).choose k * n := by
  match n with
  | 0 => omega
  | m + 1 =>
    simp only [Nat.add_sub_cancel]
    exact (Nat.choose_mul_succ_eq m k).symm

/-- `C(n+k,k)·n = C(n+k−1,k)·(n+k)` for `n ≥ 1`. -/
private theorem ratio_down_right {n k : ℕ} (hn : 1 ≤ n) :
    (n + k).choose k * n = (n + k - 1).choose k * (n + k) := by
  have h := ratio_down_left (n := n + k) (k := k) (by omega)
  have e : n + k - k = n := by omega
  rw [e] at h
  exact h

/-- `C(n,k)·k = C(n,k−1)·(n−k+1)` for `1 ≤ k ≤ n`. -/
private theorem ratio_kpred_left {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    n.choose k * k = n.choose (k - 1) * (n - k + 1) := by
  have h := Nat.choose_succ_right_eq n (k - 1)
  have e1 : k - 1 + 1 = k := by omega
  have e2 : n - (k - 1) = n - k + 1 := by omega
  rw [e1, e2] at h
  exact h

/-- `(n+k)·C(n+k−1,k−1) = C(n+k,k)·k` for `k ≥ 1`. -/
private theorem ratio_kpred_right {n k : ℕ} (hk : 1 ≤ k) :
    (n + k) * (n + k - 1).choose (k - 1) = (n + k).choose k * k := by
  have h := Nat.add_one_mul_choose_eq (n + k - 1) (k - 1)
  have e1 : n + k - 1 + 1 = n + k := by omega
  have e2 : k - 1 + 1 = k := by omega
  rw [e1, e2] at h
  exact h

/-- `C(n+1,k) = C(n,k)·(n+1)/(n+1−k)`. -/
theorem choose_up_div {n k : ℕ} (hk : k ≤ n) :
    ((n + 1).choose k : ℝ)
      = (n.choose k : ℝ) * ((n : ℝ) + 1) / ((n : ℝ) + 1 - k) := by
  have hne : (n : ℝ) + 1 - (k : ℝ) ≠ 0 := by
    have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
    have hpos : (0 : ℝ) < (n : ℝ) + 1 - (k : ℝ) := by linarith
    exact ne_of_gt hpos
  have h := ratio_up_left n k
  have hc : (((n + 1).choose k * (n + 1 - k) : ℕ) : ℝ)
      = (((n.choose k * (n + 1) : ℕ)) : ℝ) := by exact_mod_cast h
  push_cast at hc
  have hsub : ((n : ℝ) + 1 - (k : ℝ)) = (((n + 1 - k : ℕ)) : ℝ) := by
    rw [Nat.cast_sub (by omega : k ≤ n + 1), Nat.cast_add, Nat.cast_one]
  rw [← hsub] at hc
  field_simp
  linear_combination hc

/-- `C(n+k+1,k) = C(n+k,k)·(n+k+1)/(n+1)`. -/
theorem choose_up_two_div {n k : ℕ} :
    ((n + k + 1).choose k : ℝ) = ((n + k).choose k : ℝ)
        * ((n : ℝ) + (k : ℝ) + 1) / ((n : ℝ) + 1) := by
  have hne : (n : ℝ) + 1 ≠ 0 := by
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    exact ne_of_gt hpos
  have h := ratio_up_right n k
  have hc : (((n + k + 1).choose k * (n + 1) : ℕ) : ℝ)
      = (((n + k).choose k * (n + k + 1) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at hc
  field_simp
  linear_combination hc

/-- `C(n−1,k) = C(n,k)·(n−k)/n`. -/
theorem choose_down_div {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    ((n - 1).choose k : ℝ)
      = (n.choose k : ℝ) * ((n : ℝ) - k) / (n : ℝ) := by
  have hne : (n : ℝ) ≠ 0 := by
    have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact ne_of_gt hpos
  have h := ratio_down_left (k := k) hn
  have hc : (((n.choose k * (n - k) : ℕ)) : ℝ)
      = ((((n - 1).choose k * n : ℕ)) : ℝ) := by exact_mod_cast h
  push_cast at hc
  have hsub : ((n : ℝ) - (k : ℝ)) = (((n - k : ℕ)) : ℝ) := by
    rw [Nat.cast_sub hkn]
  rw [← hsub] at hc
  field_simp
  linear_combination -hc

/-- `C(n+k−1,k) = C(n+k,k)·n/(n+k)`. -/
theorem choose_down_two_div {n k : ℕ} (hn : 1 ≤ n) :
    ((n + k - 1).choose k : ℝ)
      = ((n + k).choose k : ℝ) * (n : ℝ) / ((n : ℝ) + k) := by
  have hne : (n : ℝ) + (k : ℝ) ≠ 0 := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hkpos : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hpos : (0 : ℝ) < (n : ℝ) + (k : ℝ) := by linarith
    exact ne_of_gt hpos
  have h := ratio_down_right (k := k) hn
  have hc : ((((n + k).choose k * n : ℕ)) : ℝ)
      = ((((n + k - 1).choose k * (n + k) : ℕ)) : ℝ) := by exact_mod_cast h
  push_cast at hc
  field_simp
  linear_combination -hc

/-- `C(n,k−1) = C(n,k)·k/(n−k+1)`. -/
theorem choose_kpred_div {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (n.choose (k - 1) : ℝ)
      = (n.choose k : ℝ) * (k : ℝ) / ((n : ℝ) - k + 1) := by
  have hne : (n : ℝ) - (k : ℝ) + 1 ≠ 0 := by
    have hkn' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    have hpos : (0 : ℝ) < (n : ℝ) - (k : ℝ) + 1 := by linarith
    exact ne_of_gt hpos
  have h := ratio_kpred_left hk hkn
  have hc : (((n.choose k * k : ℕ)) : ℝ)
      = (((n.choose (k - 1) * (n - k + 1) : ℕ)) : ℝ) := by exact_mod_cast h
  push_cast at hc
  have hsub : ((n : ℝ) - (k : ℝ) + 1) = (((n - k : ℕ)) : ℝ) + 1 := by
    rw [Nat.cast_sub hkn]
  rw [← hsub] at hc
  field_simp
  linear_combination -hc

/-- `C(n+k−1,k−1) = C(n+k,k)·k/(n+k)`. -/
theorem choose_kpred_two_div {n k : ℕ} (hk : 1 ≤ k) :
    ((n + k - 1).choose (k - 1) : ℝ)
      = ((n + k).choose k : ℝ) * (k : ℝ) / ((n : ℝ) + k) := by
  have hne : (n : ℝ) + (k : ℝ) ≠ 0 := by
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hnpos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpos : (0 : ℝ) < (n : ℝ) + (k : ℝ) := by linarith
    exact ne_of_gt hpos
  have h := ratio_kpred_right (n := n) hk
  have hc : ((((n + k) * (n + k - 1).choose (k - 1) : ℕ)) : ℝ)
      = ((((n + k).choose k * k : ℕ)) : ℝ) := by exact_mod_cast h
  push_cast at hc
  field_simp
  linear_combination hc

theorem binomialSummand_eq_zero {n k : ℕ} (h : n < k) : binomialSummand n k = 0 := by
  simp [binomialSummand, Nat.choose_eq_zero_of_lt h]

private theorem uCertificate_eq_zero_of_gt {n k : ℕ} (h : n < k) : uCertificate n k = 0 := by
  unfold uCertificate
  rw [binomialSummand_eq_zero h]
  ring

theorem uCertificate_top (n : ℕ) : uCertificate n (n + 1) = 0 :=
  uCertificate_eq_zero_of_gt (Nat.lt_succ_self n)

/-- uCertificate-certificate at `k = 0` (with `Uₙ(₋₁) := 0`). -/
theorem uCertificate_zero {n : ℕ} (_hn : 1 ≤ n) :
    uCertificate n 0 = ((n : ℝ) + 1) ^ 3 * binomialSummand (n + 1) 0 - recurrenceCoeff n * binomialSummand n 0
      + (n : ℝ) ^ 3 * binomialSummand (n - 1) 0 := by
  have l1 : binomialSummand (n + 1) 0 = 1 := binomialSummand_zero (n + 1)
  have l2 : binomialSummand n 0 = 1 := binomialSummand_zero n
  have l3 : binomialSummand (n - 1) 0 = 1 := binomialSummand_zero (n - 1)
  rw [l1, l2, l3]
  unfold uCertificate recurrenceCoeff
  rw [l2]
  push_cast
  ring

/-- uCertificate-certificate for `1 ≤ k ≤ n` (paper (3.3)). -/
theorem uCertificate_sub_pred {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    uCertificate n k - uCertificate n (k - 1) = ((n : ℝ) + 1) ^ 3 * binomialSummand (n + 1) k
      - recurrenceCoeff n * binomialSummand n k + (n : ℝ) ^ 3 * binomialSummand (n - 1) k := by
  have e1 : n + 1 + k = n + k + 1 := by omega
  have e2 : n - 1 + k = n + k - 1 := by omega
  have e3 : n + (k - 1) = n + k - 1 := by omega
  have hsubk : (((k - 1 : ℕ)) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk, Nat.cast_one]
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have d1 : (n : ℝ) + 1 - (k : ℝ) ≠ 0 := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 - (k : ℝ) := by linarith
    exact ne_of_gt hpos
  have d2 : (n : ℝ) + 1 ≠ 0 := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    exact ne_of_gt hpos
  have d3 : (n : ℝ) ≠ 0 := ne_of_gt hnR
  have d4 : (n : ℝ) + (k : ℝ) ≠ 0 := by
    have hpos : (0 : ℝ) < (n : ℝ) + (k : ℝ) := by linarith
    exact ne_of_gt hpos
  have d5 : (n : ℝ) - (k : ℝ) + 1 ≠ 0 := by
    have hpos : (0 : ℝ) < (n : ℝ) - (k : ℝ) + 1 := by linarith
    exact ne_of_gt hpos
  unfold uCertificate binomialSummand recurrenceCoeff
  rw [e1, e2, e3]
  rw [choose_up_div hkn, choose_up_two_div, choose_down_div hn hkn,
    choose_down_two_div hn, choose_kpred_div hk hkn, choose_kpred_two_div hk]
  rw [hsubk]
  field_simp
  ring

private theorem choose_top_step1 {n : ℕ} (hn : 1 ≤ n) :
    ((((2 * n + 2).choose (n + 1) : ℕ)) : ℝ)
      = ((((2 * n + 1).choose (n + 1) : ℕ)) : ℝ) * 2 := by
  have hne : (n : ℝ) + 1 ≠ 0 := by
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    exact ne_of_gt hpos
  have ea : (2 * n + 2).choose (n + 1) * (n + 1)
      = (2 * n + 1).choose (n + 1) * (2 * n + 2) := by
    have h := ratio_up_left (2 * n + 1) (n + 1)
    have e' : 2 * n + 1 + 1 = 2 * n + 2 := by omega
    have e : 2 * n + 2 - (n + 1) = n + 1 := by omega
    rw [e'] at h
    rw [e] at h
    exact h
  have hc : ((((2 * n + 2).choose (n + 1) * (n + 1) : ℕ)) : ℝ)
      = ((((2 * n + 1).choose (n + 1) * (2 * n + 2) : ℕ)) : ℝ) := by
    exact_mod_cast ea
  push_cast at hc
  have key : (((((2 * n + 2).choose (n + 1) : ℕ)) : ℝ)
      - ((((2 * n + 1).choose (n + 1) : ℕ)) : ℝ) * 2) * ((n : ℝ) + 1) = 0 := by
    linear_combination hc
  rcases mul_eq_zero.mp key with h | h
  · linear_combination h
  · exact absurd h hne

private theorem choose_top_step2 {n : ℕ} (_hn : 1 ≤ n) :
    ((((2 * n + 1).choose (n + 1) : ℕ)) : ℝ)
      = ((((2 * n).choose n : ℕ)) : ℝ) * (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) := by
  have hne : (n : ℝ) + 1 ≠ 0 := by
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    exact ne_of_gt hpos
  have eb : (2 * n + 1) * (2 * n).choose n
      = (2 * n + 1).choose (n + 1) * (n + 1) :=
    Nat.add_one_mul_choose_eq (2 * n) n
  have hc : ((((2 * n + 1) * (2 * n).choose n : ℕ)) : ℝ)
      = ((((2 * n + 1).choose (n + 1) * (n + 1) : ℕ)) : ℝ) := by
    exact_mod_cast eb
  push_cast at hc
  field_simp
  linear_combination -hc

theorem choose_top_ratio {n : ℕ} (hn : 1 ≤ n) :
    ((((2 * n + 2).choose (n + 1) : ℕ)) : ℝ)
      = ((((2 * n).choose n : ℕ)) : ℝ) * (2 * (2 * (n : ℝ) + 1) / ((n : ℝ) + 1)) := by
  have hne : (n : ℝ) + 1 ≠ 0 := by
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    exact ne_of_gt hpos
  rw [choose_top_step1 hn, choose_top_step2 hn]
  field_simp

/-- uCertificate-certificate at the top boundary `k = n+1`. -/
theorem uCertificate_sub_at_top {n : ℕ} (hn : 1 ≤ n) :
    uCertificate n (n + 1) - uCertificate n n = ((n : ℝ) + 1) ^ 3 * binomialSummand (n + 1) (n + 1)
      - recurrenceCoeff n * binomialSummand n (n + 1) + (n : ℝ) ^ 3 * binomialSummand (n - 1) (n + 1) := by
  have hne : (n : ℝ) + 1 ≠ 0 := by
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    exact ne_of_gt hpos
  have e1 : n + n = 2 * n := by omega
  have e2 : (n + 1) + (n + 1) = 2 * n + 2 := by omega
  rw [uCertificate_top n, binomialSummand_eq_zero (by omega : n < n + 1),
    binomialSummand_eq_zero (by omega : n - 1 < n + 1)]
  unfold uCertificate binomialSummand recurrenceCoeff
  rw [e1, e2, Nat.choose_self n, Nat.choose_self (n + 1)]
  rw [choose_top_ratio hn]
  push_cast
  field_simp
  ring

private theorem sum_lam_succ (n : ℕ) :
    ∑ k ∈ Finset.range (n + 2), binomialSummand (n + 1) k = a (n + 1) := by
  have e : n + 2 = n + 1 + 1 := by omega
  rw [e]
  exact (a_eq_sum (n + 1)).symm

private theorem sum_lam_self (n : ℕ) : ∑ k ∈ Finset.range (n + 2), binomialSummand n k = a n := by
  have e : n + 2 = (n + 1) + 1 := by omega
  rw [e, Finset.sum_range_succ, binomialSummand_eq_zero (by omega : n < n + 1), add_zero]
  exact (a_eq_sum n).symm

private theorem sum_lam_pred {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 2), binomialSummand (n - 1) k = a (n - 1) := by
  have hsub : Finset.range (n - 1 + 1) ⊆ Finset.range (n + 2) := by
    intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  have h0 : ∀ x ∈ Finset.range (n + 2), x ∉ Finset.range (n - 1 + 1) →
      binomialSummand (n - 1) x = 0 := by
    intro x hx hx2
    simp only [Finset.mem_range, not_lt] at hx hx2
    apply binomialSummand_eq_zero
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hx2
  rw [a_eq_sum]
  exact (Finset.sum_subset hsub h0).symm

private theorem uCertificate_telescope (n m : ℕ) :
    ∑ j ∈ Finset.range m, (uCertificate n (j + 1) - uCertificate n j) = uCertificate n m - uCertificate n 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

/-- The three-term recurrence for `a` (paper (3.2), shifted). -/
theorem a_recurrence_aux {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) + 1) ^ 3 * a (n + 1) - recurrenceCoeff n * a n + (n : ℝ) ^ 3 * a (n - 1)
      = 0 := by
  have hLHS : ∑ k ∈ Finset.range (n + 2),
        (((n : ℝ) + 1) ^ 3 * binomialSummand (n + 1) k - recurrenceCoeff n * binomialSummand n k
          + (n : ℝ) ^ 3 * binomialSummand (n - 1) k)
      = ((n : ℝ) + 1) ^ 3 * a (n + 1) - recurrenceCoeff n * a n
        + (n : ℝ) ^ 3 * a (n - 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, sum_lam_succ n, sum_lam_self n,
      sum_lam_pred hn]
  have hmid : ∀ j ∈ Finset.range (n + 1),
        (((n : ℝ) + 1) ^ 3 * binomialSummand (n + 1) (j + 1) - recurrenceCoeff n * binomialSummand n (j + 1)
          + (n : ℝ) ^ 3 * binomialSummand (n - 1) (j + 1))
        = uCertificate n (j + 1) - uCertificate n j := by
    intro j hj
    simp only [Finset.mem_range] at hj
    by_cases hjn : j + 1 ≤ n
    · have h := (uCertificate_sub_pred hn (by omega : 1 ≤ j + 1) hjn).symm
      rwa [show j + 1 - 1 = j from by omega] at h
    · have e2 : j = n := by omega
      subst e2
      exact (uCertificate_sub_at_top hn).symm
  have h0 : (((n : ℝ) + 1) ^ 3 * binomialSummand (n + 1) 0 - recurrenceCoeff n * binomialSummand n 0
      + (n : ℝ) ^ 3 * binomialSummand (n - 1) 0) = uCertificate n 0 := (uCertificate_zero hn).symm
  have hcongr : ∑ j ∈ Finset.range (n + 1),
        (((n : ℝ) + 1) ^ 3 * binomialSummand (n + 1) (j + 1) - recurrenceCoeff n * binomialSummand n (j + 1)
          + (n : ℝ) ^ 3 * binomialSummand (n - 1) (j + 1))
      = ∑ j ∈ Finset.range (n + 1), (uCertificate n (j + 1) - uCertificate n j) :=
    Finset.sum_congr rfl hmid
  calc ((n : ℝ) + 1) ^ 3 * a (n + 1) - recurrenceCoeff n * a n + (n : ℝ) ^ 3 * a (n - 1)
      = ∑ k ∈ Finset.range (n + 2),
          (((n : ℝ) + 1) ^ 3 * binomialSummand (n + 1) k - recurrenceCoeff n * binomialSummand n k
            + (n : ℝ) ^ 3 * binomialSummand (n - 1) k) := hLHS.symm
    _ = (∑ j ∈ Finset.range (n + 1),
            (((n : ℝ) + 1) ^ 3 * binomialSummand (n + 1) (j + 1) - recurrenceCoeff n * binomialSummand n (j + 1)
              + (n : ℝ) ^ 3 * binomialSummand (n - 1) (j + 1)))
          + (((n : ℝ) + 1) ^ 3 * binomialSummand (n + 1) 0 - recurrenceCoeff n * binomialSummand n 0
            + (n : ℝ) ^ 3 * binomialSummand (n - 1) 0) := by rw [Finset.sum_range_succ']
    _ = (uCertificate n (n + 1) - uCertificate n 0) + uCertificate n 0 := by
        rw [hcongr, uCertificate_telescope n (n + 1), h0]
    _ = 0 := by rw [uCertificate_top n, sub_add_cancel]


end Internal

end Apery
