/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.BitIndices
public import MathlibExt.NumberTheory.TwoComplexity
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.IntervalCases
import MathlibExt.NumberTheory.TwoComplexityComplexityLPowAddPow
import MathlibExt.NumberTheory.TwoComplexityLowerBound

/-!
# Binary exclusions for 2-complexity

Each of the exceptional forms in Zhang's Corollary 4 is a sum of at most four powers of two.
Adding a single power of two increases the number of set bits by at most one: it can carry
through existing set bits. Thus the exclusion also works when exponents coincide. In particular,
for a positive even number with at least five distinct powers in its binary expansion, the
2-complexity is at least its real base-2 logarithm plus two. The binary exclusions and the
sum-of-two-powers formula also give the exact 2-complexity of $2^m \cdot 6^r$ for natural numbers
$m$ and $1 \le r \le 7$. For natural $m$ and $8 \le r \le 9$, the 2-complexity is between
$m + 3r - 1$ and $m + 3r$.

## References

* Pengcheng Zhang, *The 2-Complexity of Even Positive Integers*, INTEGERS 24 (2024),
  Article A109, pp. 1–11, Corollaries 3 and 4 (the five-power clause is in Corollary 4, p. 9).
  For the powers of six, see Proposition 5 (p. 9) and Theorem 2(1) (p. 2), using Lemma 3
  and Corollaries 2 and 4. The bounds for $8 \le r \le 9$ use the same construction by products
  as `complexityL_two_pow_mul_six_pow_eq` in this module.
  <https://math.colgate.edu/~integers/y109/y109.pdf>
-/

set_option autoImplicit false

namespace MathlibExt.NumberTheory.TwoComplexityWanted

private theorem length_bitIndices_add_one_le (n : ℕ) :
    (n + 1).bitIndices.length ≤ n.bitIndices.length + 1 := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    cases b
    · simp
    · rw [Nat.bit_true, show 2 * n + 1 + 1 = 2 * (n + 1) by omega]
      simpa using ih.trans (Nat.le_succ _)

private theorem length_bitIndices_add_two_pow_le (n k : ℕ) :
    (n + 2 ^ k).bitIndices.length ≤ n.bitIndices.length + 1 := by
  induction k generalizing n with
  | zero => simpa using length_bitIndices_add_one_le n
  | succ k ih =>
    cases n using Nat.bitCasesOn with
    | bit b n =>
      rw [pow_succ']
      change (Nat.bit b n + Nat.bit false (2 ^ k)).bitIndices.length ≤ _
      rw [← Nat.bit_add']
      cases b
      · simpa only [Nat.bitIndices_bit_false, List.length_map] using ih n
      · simpa only [Nat.bitIndices_bit_true, List.length_cons, List.length_map] using
          Nat.succ_le_succ (ih n)

private theorem length_bitIndices_sum_two_pow_le (es : List ℕ) :
    ((es.map (fun e ↦ 2 ^ e)).sum).bitIndices.length ≤ es.length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, add_comm (2 ^ e)]
    exact (length_bitIndices_add_two_pow_le _ e).trans (Nat.succ_le_succ ih)

/-- **Five set bits exclude the exceptional 2-complexity forms.** If the binary expansion of a
natural number $n$ has more than four set bits, then $n$ is neither a sum of two powers of two
with ordered natural exponents nor one of Zhang's four exceptional forms at the natural index $m$.
-/
public theorem not_twoComplexity_forms_of_four_lt_bitIndices_length {m n : ℕ}
    (h : 4 < n.bitIndices.length) :
    (¬ ∃ a b : ℕ, a ≤ b ∧ n = 2 ^ a + 2 ^ b) ∧ ¬ twoComplexityAddTwoForm m n := by
  have hsum (es : List ℕ) (hlen : es.length ≤ 4) : n ≠ (es.map (fun e ↦ 2 ^ e)).sum := by
    intro heq
    rw [heq] at h
    exact h.not_ge ((length_bitIndices_sum_two_pow_le es).trans hlen)
  constructor
  · rintro ⟨a, b, _, heq⟩
    exact hsum [a, b] (by simp) (by simpa using heq)
  · rintro (⟨a, b, _, _, _, heq⟩ | ⟨a, b, c, _, _, _, _, _, heq⟩ |
      ⟨a, _, _, heq⟩ | ⟨_, heq⟩)
    · exact hsum [m, a, b] (by simp) (by simpa [add_assoc] using heq)
    · exact hsum [m, a, b, c] (by simp) (by simpa [add_assoc] using heq)
    · exact hsum [m, m - 3, a, a - 1] (by simp) (by simpa [add_assoc] using heq)
    · exact hsum [m, m - 5, m - 6, m - 7] (by simp) (by simpa [add_assoc] using heq)

/-- **Lower bound for the 2-complexity of even sums of five or more distinct powers of two.**
Write $\|n\|_2$ for the 2-complexity of $n$. Let $n \ge 1$ be an even natural number and let $S$
be a finite set of natural numbers with at least five elements such that $n = \sum_{e \in S} 2^e$.
Then $\log_2 n + 2 \le \|n\|_2$, where $\log_2$ is the real base-2 logarithm.

This is a particular case of Corollary 4 of the source.

Source: Pengcheng Zhang, "The 2-Complexity of Even Positive
Integers", Corollary 4. -/
public theorem logb_two_add_two_le_of_five_powers (n : ℕ)
    (s : Finset ℕ) (h2n : 2 ∣ n) (hn : 1 ≤ n)
    (hs : n = ∑ e ∈ s, 2 ^ e) (hcard : 5 ≤ s.card) :
    Real.logb 2 n + 2 ≤ (complexityL 2 n : ℝ) := by
  have hsum : n = (s.sort.map (fun e ↦ 2 ^ e)).sum := by
    rw [hs, Finset.sum_eq_multiset_sum, ← Finset.sort_eq s (· ≤ ·),
      Multiset.map_coe, Multiset.sum_coe]
  have hbits : 4 < n.bitIndices.length := by
    rw [hsum, Nat.bitIndices_sum_map_two_pow s.sortedLT_sort, Finset.length_sort]
    exact hcard
  let m := Nat.log 2 n
  obtain ⟨hpow, hform⟩ := not_twoComplexity_forms_of_four_lt_bitIndices_length (m := m) hbits
  have hlo : 2 ^ m < n := by
    refine lt_of_le_of_ne (Nat.pow_log_le_self 2 (by omega)) ?_
    intro heq
    rw [← heq, Nat.bitIndices_two_pow] at hbits
    simp at hbits
  exact logb_two_add_two_le m n h2n hn hlo (Nat.lt_pow_succ_log_self (by decide) n).le hpow hform

private theorem canBuild_six_pow (r : ℕ) (hr : 1 ≤ r) : CanBuild 2 (3 * r) (6 ^ r) := by
  have h6 : CanBuild 2 3 6 := (CanBuild.base.mul CanBuild.base).add CanBuild.base
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => simpa using h6
    | succ r => simpa only [pow_succ, Nat.mul_succ] using (ih (by omega)).mul h6

/-- **The 2-complexity of $2^m \cdot 6^r$ for $1 \le r \le 7$.** Write $\|n\|_2$ for the
$2$-complexity of $n$. For all natural numbers $m$ and $r$ with $1 \le r \le 7$, one has
$\|2^m \cdot 6^r\|_2 = m + 3r$.

Source: Pengcheng Zhang, "The 2-Complexity of Even Positive
Integers", Proposition 5 and Theorem 2. -/
public theorem complexityL_two_pow_mul_six_pow_eq (m r : ℕ)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 7) :
    complexityL 2 (2 ^ m * 6 ^ r) = m + 3 * r := by
  by_cases hr : 3 ≤ r
  · apply le_antisymm
    · apply complexityL_min_le
      have h := canBuild_six_pow r hr1
      cases m with
      | zero => simpa only [pow_zero, one_mul, zero_add] using h
      | succ m => exact (canBuild_max 2 (m + 1) (by decide) (by omega)).1.mul h
    · let n := 2 ^ m * 6 ^ r
      let s : ℕ := if r ≤ 4 then 1 else 2
      let d := 3 * r - s - 1
      -- The needed logarithmic offset is one for r = 3, 4 and two for r = 5, 6, 7.
      have hlo : 2 ^ (m + d) < n := by
        dsimp only [n]
        rw [pow_add]
        apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos m)
        dsimp only [d, s]
        interval_cases r <;> decide
      have hhi : n ≤ 2 ^ (m + d + 1) := by
        dsimp only [n]
        rw [add_assoc, pow_add]
        apply Nat.mul_le_mul_left
        dsimp only [d, s]
        interval_cases r <;> decide
      have heven : 2 ∣ n := dvd_mul_of_dvd_right (dvd_pow (by decide) (by omega)) _
      have hpos : 0 < n := (Nat.two_pow_pos _).trans hlo
      have hlower : Real.logb 2 n + s ≤ (complexityL 2 n : ℝ) := by
        dsimp only [s]
        split_ifs with hs
        · have hbits : 2 < n.bitIndices.length := by
            dsimp only [n]
            rw [Nat.bitIndices_two_pow_mul, List.length_map]
            interval_cases r <;> decide
          rw [Nat.cast_one]
          apply logb_two_add_one_le n heven hpos
          rintro ⟨a, b, _, heq⟩
          rw [heq] at hbits
          exact hbits.not_ge (by simpa using length_bitIndices_sum_two_pow_le [a, b])
        · rw [Nat.cast_ofNat]
          have hbits : 4 < n.bitIndices.length := by
            dsimp only [n]
            rw [Nat.bitIndices_two_pow_mul, List.length_map]
            have : 5 ≤ r := by omega
            interval_cases r <;> decide
          obtain ⟨hpow, hform⟩ := not_twoComplexity_forms_of_four_lt_bitIndices_length hbits
          exact logb_two_add_two_le (m + d) n heven hpos hlo hhi hpow hform
      have hlog : ((m + d : ℕ) : ℝ) < Real.logb 2 n := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by exact_mod_cast hpos), Real.rpow_natCast]
        exact_mod_cast hlo
      have hcost : m + d + s < complexityL 2 n := by
        exact_mod_cast (show (((m + d : ℕ) : ℝ) + s) < (complexityL 2 n : ℝ) by linarith)
      have hs : s ≤ 2 := by dsimp only [s]; split_ifs <;> decide
      change m + 3 * r ≤ complexityL 2 n
      dsimp only [d] at hcost
      omega
  · have hr' : r = 1 ∨ r = 2 := by omega
    rcases hr' with rfl | rfl
    · have hn : 2 ^ m * 6 ^ 1 = 2 ^ (m + 2) + 2 ^ (m + 1) := by
        rw [pow_add, pow_add, ← mul_add, show (6 : ℕ) ^ 1 = 2 ^ 2 + 2 ^ 1 by decide]
      rw [hn]
      simpa only [mul_one, ← Nat.add_assoc] using
        complexityL_pow_add_pow 2 (m + 2) (m + 1) (by decide) (by omega) (by omega)
    · have hn : 2 ^ m * 6 ^ 2 = 2 ^ (m + 5) + 2 ^ (m + 2) := by
        rw [pow_add, pow_add, ← mul_add, show (6 : ℕ) ^ 2 = 2 ^ 5 + 2 ^ 2 by decide]
      rw [hn]
      simpa only [← Nat.add_assoc] using
        complexityL_pow_add_pow 2 (m + 5) (m + 2) (by decide) (by omega) (by omega)

/-- **Bounds for the 2-complexity of $2^m \cdot 6^r$ when $8 \le r \le 9$.** Write $\|n\|_2$ for
the $2$-complexity of $n$. For all natural numbers $m$ and $r$ with $8 \le r \le 9$, one has
$m + 3r - 1 \le \|2^m \cdot 6^r\|_2 \le m + 3r$.

Source: Pengcheng Zhang, "The 2-Complexity of Even Positive
Integers", Proposition 5 and Theorem 2. -/
public theorem complexityL_two_pow_mul_six_pow_bounds
    (m r : ℕ) (hr1 : 8 ≤ r) (hr2 : r ≤ 9) :
    m + 3 * r - 1 ≤ complexityL 2 (2 ^ m * 6 ^ r) ∧
      complexityL 2 (2 ^ m * 6 ^ r) ≤ m + 3 * r
    := by
  constructor
  · let n := 2 ^ m * 6 ^ r
    let d := 3 * r - 4
    have hlo : 2 ^ (m + d) < n := by
      dsimp only [n]
      rw [pow_add]
      apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos m)
      dsimp only [d]
      interval_cases r <;> decide
    have hhi : n ≤ 2 ^ (m + d + 1) := by
      dsimp only [n]
      rw [add_assoc, pow_add]
      apply Nat.mul_le_mul_left
      dsimp only [d]
      interval_cases r <;> decide
    have hbits : 4 < n.bitIndices.length := by
      dsimp only [n]
      rw [Nat.bitIndices_two_pow_mul, List.length_map]
      interval_cases r <;> decide
    obtain ⟨hpow, hform⟩ := not_twoComplexity_forms_of_four_lt_bitIndices_length hbits
    have heven : 2 ∣ n := dvd_mul_of_dvd_right (dvd_pow (by decide) (by omega)) _
    have hpos : 0 < n := (Nat.two_pow_pos _).trans hlo
    have hlower := logb_two_add_two_le (m + d) n heven hpos hlo hhi hpow hform
    have hlog : ((m + d : ℕ) : ℝ) < Real.logb 2 n := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by exact_mod_cast hpos), Real.rpow_natCast]
      exact_mod_cast hlo
    have hcost : m + d + 2 < complexityL 2 n := by
      exact_mod_cast (show ((m + d : ℕ) : ℝ) + 2 < (complexityL 2 n : ℝ) by linarith)
    change m + 3 * r - 1 ≤ complexityL 2 n
    dsimp only [d] at hcost
    omega
  · apply complexityL_min_le
    have h := canBuild_six_pow r (by omega)
    cases m with
    | zero => simpa only [pow_zero, one_mul, zero_add] using h
    | succ m => exact (canBuild_max 2 (m + 1) (by decide) (by omega)).1.mul h

end MathlibExt.NumberTheory.TwoComplexityWanted
