/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Binomial
import Mathlib.Data.Nat.Choose.Central
import MathlibExt.Probability.Distributions.BinomialMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recursive binomial expectations and fair-coin atom bounds

The binomial expectation obeys a recursion that adds one Bernoulli trial at a time. The
second centered moment controls the lower tail; for fair coins, the central binomial
coefficient bounds every atom. These elementary estimates apply also at small trial counts.
-/

@[expose] public section

namespace MathlibExt.Probability

open Finset MeasureTheory ProbabilityTheory
open scoped unitInterval

/-- Average a function of the number of successes by adding one trial at a time. For
`p ∈ [0, 1]`, this is integration against the binomial law (`countMean_eq_integral_binomial`). -/
noncomputable def countMean (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | n + 1, f => (1 - p) * countMean p n f + p * countMean p n (fun k => f (k + 1))

/-- The count expectation of a constant is that constant. -/
lemma countMean_const (p c : ℝ) (n : ℕ) : countMean p n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [countMean, ih]; ring

/-- The count expectation is additive in the function being averaged. -/
lemma countMean_add (p : ℝ) (n : ℕ) (f g : ℕ → ℝ) :
    countMean p n (fun k => f k + g k) = countMean p n f + countMean p n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [countMean, ih]; ring

/-- Constant factors can be pulled out of the count expectation. -/
lemma countMean_mul (p c : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    countMean p n (fun k => c * f k) = c * countMean p n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [countMean, ih]; ring

/-- The count expectation only sees values on counts at most the number of trials. -/
lemma countMean_congr (p : ℝ) (n : ℕ) {f g : ℕ → ℝ} (h : ∀ k ≤ n, f k = g k) :
    countMean p n f = countMean p n g := by
  induction n generalizing f g with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [countMean, countMean, ih (fun k hk => h k (Nat.le_succ_of_le hk)),
      ih (fun k hk => h (k + 1) (Nat.succ_le_succ hk))]

/-- For a probability parameter, the count expectation is monotone on its support. -/
lemma countMean_mono {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : ℕ) {f g : ℕ → ℝ}
    (h : ∀ k ≤ n, f k ≤ g k) : countMean p n f ≤ countMean p n g := by
  induction n generalizing f g with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hp.2))
      (mul_le_mul_of_nonneg_left ?_ hp.1)
    · exact ih fun k hk => h k (Nat.le_succ_of_le hk)
    · exact ih fun k hk => h (k + 1) (Nat.succ_le_succ hk)

/-- Count expectations commute with finite sums of functions. -/
lemma countMean_sum {ι : Type*} (p : ℝ) (n : ℕ) (s : Finset ι) (f : ι → ℕ → ℝ) :
    countMean p n (fun k => ∑ i ∈ s, f i k) = ∑ i ∈ s, countMean p n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [countMean_const]
  | insert i s hi ih => simp [sum_insert hi, countMean_add, ih]

/-- The probability weight of exactly `k` successes equals the binomial mass, including
zero weight when `k > n`. The polynomial identity also holds for real `p` outside `[0, 1]`. -/
lemma countMean_atom (p : ℝ) (n k : ℕ) :
    countMean p n (fun j => if j = k then 1 else 0) =
      (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
  induction n generalizing k with
  | zero => cases k <;> simp [countMean]
  | succ n ih =>
    by_cases hk : k ≤ n + 1
    · cases k with
      | zero => simp [countMean, ih, countMean_const, pow_succ]; ring
      | succ k =>
        rw [countMean, show (fun j : ℕ => if j + 1 = k + 1 then (1 : ℝ) else 0) =
          (fun j => if j = k then 1 else 0) by funext j; simp, ih, ih,
          Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub]
        by_cases hkn : k < n
        · rw [show (1 - p) ^ (n - k) = (1 - p) ^ (n - (k + 1)) * (1 - p) by
            rw [← pow_succ, show n - (k + 1) + 1 = n - k by omega]]
          rw [pow_succ p]
          ring
        · have hkn' : n = k := by omega
          subst k
          simp [Nat.choose_succ_self, pow_succ]
          ring
    · have hleft : countMean p (n + 1) (fun j => if j = k then 1 else 0) = 0 := by
        calc
          _ = countMean p (n + 1) (fun _ => 0) := by
            apply countMean_congr
            intro j hj
            simp [show j ≠ k by omega]
          _ = 0 := countMean_const ..
      simp [hleft, Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]

/-- Express the recursive expectation as a finite sum over its binomial weights. -/
lemma countMean_eq_sum (p : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    countMean p n f = ∑ k ∈ range (n + 1),
      ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) * f k := by
  calc
    countMean p n f = countMean p n (fun j =>
        ∑ k ∈ range (n + 1), f k * (if j = k then 1 else 0)) := by
      apply countMean_congr
      intro j hj
      rw [sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_iff.mpr hj))]
      · simp
      · intro k _ hk
        simp [Ne.symm hk]
    _ = _ := by
      rw [countMean_sum]
      exact sum_congr rfl fun k _ => by rw [countMean_mul, countMean_atom, mul_comm (f k)]

/-- The recursive average agrees with the usual expectation for the binomial distribution. -/
lemma countMean_eq_integral_binomial (p : I) (n : ℕ) (f : ℕ → ℝ) :
    countMean p n f = ∫ x, f x ∂binomial n p := by
  rw [countMean_eq_sum, integral_binomial, Nat.range_succ_eq_Iic]
  rfl

private lemma countMean_centered_sq {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : ℕ) :
    countMean p n (fun k => ((k : ℝ) - n * p) ^ 2) = n * p * (1 - p) := by
  let p' : I := ⟨p, hp⟩
  have hcast : AEMeasurable (Nat.cast : ℕ → ℝ) (binomial n p') :=
    Measurable.of_discrete.aemeasurable
  have hlaw : HasLaw (Nat.cast : ℕ → ℝ) ((binomial n p').map Nat.cast) (binomial n p') :=
    hasLaw_map hcast
  have hv := variance_of_hasLaw_binomial hlaw
  rw [variance_eq_integral hcast, integral_of_hasLaw_binomial hlaw] at hv
  rw [countMean_eq_integral_binomial p']
  simpa only [show (p' : ℝ) = p from rfl, mul_comm p (n : ℝ)] using hv

/-- The probability of fewer than half the expected successes is at most
`4 * (1 - p) / (n * p)` for a positive number of trials and `0 < p ≤ 1`. -/
lemma countMean_lt_half_expectation_le {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) {n : ℕ} (hn : 0 < n) :
    countMean p n (fun k => if (k : ℝ) < n * p / 2 then 1 else 0) ≤
      4 * (1 - p) / (n * p) := by
  let m : ℝ := n * p
  have hm : 0 < m := mul_pos (Nat.cast_pos.mpr hn) hp
  have hd : 0 < (m / 2) ^ 2 := by positivity
  calc
    _ ≤ countMean p n (fun k => (1 / (m / 2) ^ 2) * ((k : ℝ) - m) ^ 2) := by
      apply countMean_mono ⟨hp.le, hp₁⟩
      intro k _
      change (if (k : ℝ) < m / 2 then 1 else 0) ≤ _
      split
      · rename_i hk
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hd, one_mul]
        have h : (k : ℝ) - m ≤ -(m / 2) := by linarith
        nlinarith [mul_nonneg (show 0 ≤ -(m / 2) - ((k : ℝ) - m) by linarith)
          (show 0 ≤ -(m / 2) - ((k : ℝ) - m) + m by linarith)]
      · positivity
    _ = _ := by
      rw [countMean_mul, countMean_centered_sq ⟨hp.le, hp₁⟩ n]
      change (1 / (m / 2) ^ 2) * (m * (1 - p)) = 4 * (1 - p) / m
      field_simp
      ring

private noncomputable def centralAtom (n : ℕ) : ℝ := (n.centralBinom : ℝ) / (4 : ℝ) ^ n

private lemma centralAtom_succ (n : ℕ) :
    centralAtom (n + 1) = centralAtom n * ((2 * n + 1 : ℝ) / (2 * (n + 1))) := by
  have h : ((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ) =
      2 * (2 * (n : ℝ) + 1) * (n.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold centralAtom
  rw [pow_succ]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  linear_combination 2 * h

private lemma centralAtom_sq_le (n : ℕ) : ((n : ℝ) + 1) * centralAtom n ^ 2 ≤ 1 := by
  induction n with
  | zero => norm_num [centralAtom]
  | succ n ih =>
    have hh : ((n : ℝ) + 2) * ((2 * n + 1 : ℝ) / (2 * (n + 1))) ^ 2 ≤ (n : ℝ) + 1 := by
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    rw [centralAtom_succ, mul_pow]
    push_cast
    rw [show (n : ℝ) + 1 + 1 = n + 2 by ring, mul_left_comm _ (centralAtom n ^ 2),
      mul_comm (centralAtom n ^ 2)]
    exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans ih

private lemma choose_fair_le_centralAtom (n k : ℕ) :
    (n.choose k : ℝ) / (2 : ℝ) ^ n ≤ centralAtom (n / 2) := by
  obtain hn | hn : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
  · conv_lhs => rw [hn]
    unfold centralAtom
    rw [show (2 : ℝ) ^ (2 * (n / 2)) = 4 ^ (n / 2) by rw [pow_mul]; norm_num]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.choose_le_centralBinom k (n / 2))
      (by positivity)
  · conv_lhs => rw [hn]
    let m := n / 2
    change ((2 * m + 1).choose k : ℝ) / 2 ^ (2 * m + 1) ≤ centralAtom m
    have hc : ((2 * m + 1).choose k : ℝ) ≤ 2 * (m.centralBinom : ℝ) := by
      cases k with
      | zero => simpa using (show 1 ≤ 2 * (m.centralBinom : ℝ) by
          have h : (1 : ℝ) ≤ (m.centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos m
          linarith)
      | succ k =>
        rw [Nat.choose_succ_succ, Nat.cast_add]
        have hk₀ : ((2 * m).choose k : ℝ) ≤ m.centralBinom := by
          exact_mod_cast Nat.choose_le_centralBinom k m
        have hk₁ : ((2 * m).choose (k + 1) : ℝ) ≤ m.centralBinom := by
          exact_mod_cast Nat.choose_le_centralBinom (k + 1) m
        linarith
    calc
      _ ≤ (2 * (m.centralBinom : ℝ)) / 2 ^ (2 * m + 1) :=
        div_le_div_of_nonneg_right hc (by positivity)
      _ = _ := by
        unfold centralAtom
        rw [pow_succ, show (2 : ℝ) ^ (2 * m) = 4 ^ m by rw [pow_mul]; norm_num]
        field_simp

/-- The mass of any atom of a fair binomial law satisfies
`(⌊n/2⌋ + 1) * mass² ≤ 1`, including when `n = 0`. This follows from the central binomial
recurrence, with odd `n` bounded by averaging two neighboring atoms for `n - 1`. -/
lemma countMean_half_atom_sq_le (n k : ℕ) :
    ((↑(n / 2) : ℝ) + 1) * countMean (1 / 2) n (fun j => if j = k then 1 else 0) ^ 2 ≤ 1 := by
  rw [countMean_atom]
  by_cases hk : k ≤ n
  · rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, mul_assoc, ← pow_add, Nat.add_sub_of_le hk,
      div_pow, one_pow, mul_one_div]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (choose_fair_le_centralAtom n k) 2)
      (by positivity)).trans (centralAtom_sq_le (n / 2))
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]

/-- Fair binomial atom masses become uniformly small as the number of trials grows. -/
lemma exists_countMean_half_atom_le {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ,
      countMean (1 / 2) n (fun j => if j = k then 1 else 0) ≤ ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε ^ 2)
  refine ⟨2 * M, fun n hn k => ?_⟩
  have hMn : (M : ℝ) ≤ (↑(n / 2) : ℝ) := by exact_mod_cast (show M ≤ n / 2 by omega)
  have hfac : 0 < (↑(n / 2) : ℝ) + 1 := by positivity
  have hlo : 1 < ((↑(n / 2) : ℝ) + 1) * ε ^ 2 :=
    (div_lt_iff₀ (by positivity)).mp (hM.trans_le (by linarith))
  by_contra! h
  have hs : ε ^ 2 ≤ countMean (1 / 2) n (fun j => if j = k then 1 else 0) ^ 2 :=
    pow_le_pow_left₀ hε.le h.le 2
  exact (not_lt_of_ge (countMean_half_atom_sq_le n k))
    (hlo.trans_le (mul_le_mul_of_nonneg_left hs hfac.le))

end MathlibExt.Probability
