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
$m$ and $r$ with $1 \le r \le 7$. For natural numbers $m$ and $r$ with $8 \le r \le 9$, the
2-complexity is between $m + 3r - 1$ and $m + 3r$.

## References

* Pengcheng Zhang, *The 2-Complexity of Even Positive Integers*, INTEGERS 24 (2024),
  Article A109, pp. 1–11, Corollaries 3 and 4 (the five-power clause is in Corollary 4, p. 9).
  For the powers of six, see Proposition 5 (p. 9) and Theorem 2(1) (p. 2), using Lemma 3
  and Corollaries 2 and 4. The shared estimates for binary shifts also give the bounds for
  powers of ten in Proposition 6 (pp. 9–10).
  <https://math.colgate.edu/~integers/y109/y109.pdf>
* ATLAS: the shifted-power estimates generalize the private proofs in
  `MathlibExt.NumberTheory.TwoComplexityTenPowFive`.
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

private theorem logb_two_add_two_le_of_four_lt_bitIndices_length {n : ℕ}
    (h2n : 2 ∣ n) (hn : 1 ≤ n) (hbits : 4 < n.bitIndices.length) :
    Real.logb 2 n + 2 ≤ (complexityL 2 n : ℝ) := by
  let m := Nat.log 2 n
  obtain ⟨hpow, hform⟩ := not_twoComplexity_forms_of_four_lt_bitIndices_length (m := m) hbits
  have hlo : 2 ^ m < n := by
    refine lt_of_le_of_ne (Nat.pow_log_le_self 2 (by omega)) ?_
    intro heq
    rw [← heq, Nat.bitIndices_two_pow] at hbits
    simp at hbits
  exact logb_two_add_two_le m n h2n hn hlo (Nat.lt_pow_succ_log_self (by decide) n).le hpow hform

/-- **Lower bound for the 2-complexity of even sums of five or more distinct powers of two.**
Write $\|n\|_2$ for the 2-complexity of $n$. Let $n$ be an even natural number and let $S$ be a
finite set of natural numbers with at least five elements such that $n = \sum_{e \in S} 2^e$.
This sum is positive. Then $\log_2 n + 2 \le \|n\|_2$, where $\log_2$ is the real base-2 logarithm.

This is a particular case of Corollary 4 of the source.

Source: Pengcheng Zhang, "The 2-Complexity of Even Positive
Integers", Corollary 4. -/
public theorem logb_two_add_two_le_of_five_powers (n : ℕ)
    (s : Finset ℕ) (h2n : 2 ∣ n)
    (hs : n = ∑ e ∈ s, 2 ^ e) (hcard : 5 ≤ s.card) :
    Real.logb 2 n + 2 ≤ (complexityL 2 n : ℝ) := by
  have hsum : n = (s.sort.map (fun e ↦ 2 ^ e)).sum := by
    rw [hs, Finset.sum_eq_multiset_sum, ← Finset.sort_eq s (· ≤ ·),
      Multiset.map_coe, Multiset.sum_coe]
  have hbits : 4 < n.bitIndices.length := by
    rw [hsum, Nat.bitIndices_sum_map_two_pow s.sortedLT_sort, Finset.length_sort]
    exact hcard
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at hbits)
  exact logb_two_add_two_le_of_four_lt_bitIndices_length h2n hn hbits

-- A strict bound on the logarithm rules out the next integer cost as well.
private theorem add_succ_le_complexityL_of_logb_two {e n c : ℕ} (h : 2 ^ e < n)
    (hle : Real.logb 2 n + c ≤ (complexityL 2 n : ℝ)) : e + c + 1 ≤ complexityL 2 n := by
  have hpos := (Nat.two_pow_pos _).trans h
  have hlog : (e : ℝ) < Real.logb 2 n := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by exact_mod_cast hpos), Real.rpow_natCast]
    exact_mod_cast h
  exact_mod_cast (show (e : ℝ) + c < (complexityL 2 n : ℝ) by linarith)

/-- **A lower bound after a binary shift.** Let $m$, $d$ and $n$ be natural numbers. If $n$ is
even, has at least five set bits, and exceeds $2^d$, then the 2-complexity of $2^m n$ is at least
$m + d + 3$. -/
public theorem le_complexityL_two_pow_mul_of_four_lt_bitIndices_length (m d n : ℕ)
    (h2n : 2 ∣ n) (hlo : 2 ^ d < n) (hbits : 4 < n.bitIndices.length) :
    m + d + 3 ≤ complexityL 2 (2 ^ m * n) := by
  have hlo' : 2 ^ (m + d) < 2 ^ m * n := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left hlo (Nat.two_pow_pos m)
  have hbits' : 4 < (2 ^ m * n).bitIndices.length := by
    rwa [Nat.bitIndices_two_pow_mul, List.length_map]
  have hle := logb_two_add_two_le_of_four_lt_bitIndices_length
    (dvd_mul_of_dvd_right h2n _) ((Nat.two_pow_pos _).trans hlo') hbits'
  exact add_succ_le_complexityL_of_logb_two (c := 2) hlo' (by exact hle)

/-- **An upper bound for shifted powers.** Let $m$, $r$, $k$ and $n$ be natural numbers with
$r \ge 1$. If $n$ can be built with $k$ copies of two, then $2^m n^r$ has 2-complexity at most
$m + kr$. -/
public theorem complexityL_two_pow_mul_pow_le_of_canBuild {k n : ℕ} (h : CanBuild 2 k n)
    (m r : ℕ) (hr : 1 ≤ r) : complexityL 2 (2 ^ m * n ^ r) ≤ m + k * r := by
  have hpow : CanBuild 2 (k * r) (n ^ r) := by
    induction r, hr using Nat.le_induction with
    | base => simpa only [mul_one, pow_one] using h
    | succ r _ ih => simpa only [Nat.mul_succ, pow_succ] using ih.mul h
  apply complexityL_min_le
  cases m with
  | zero => simpa only [pow_zero, one_mul, zero_add] using hpow
  | succ m => exact (canBuild_max 2 (m + 1) (by decide) (by omega)).1.mul hpow

private theorem canBuild_six : CanBuild 2 3 6 :=
  (CanBuild.base.mul CanBuild.base).add CanBuild.base

/-- **The 2-complexity of $2^m \cdot 6^r$ for $1 \le r \le 7$.** Write $\|n\|_2$ for the
$2$-complexity of $n$. For all natural numbers $m$ and $r$ with $1 \le r \le 7$, one has
$\|2^m \cdot 6^r\|_2 = m + 3r$.

Source: Pengcheng Zhang, "The 2-Complexity of Even Positive
Integers", Proposition 5 and Theorem 2. -/
public theorem complexityL_two_pow_mul_six_pow_eq (m r : ℕ)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 7) :
    complexityL 2 (2 ^ m * 6 ^ r) = m + 3 * r := by
  by_cases hr : 3 ≤ r
  · refine le_antisymm (complexityL_two_pow_mul_pow_le_of_canBuild canBuild_six m r hr1) ?_
    have heven : 2 ∣ (6 : ℕ) ^ r := dvd_pow (by decide) (by omega)
    by_cases hs : r ≤ 4
    · let d := 3 * r - 2
      have hlo : 2 ^ (m + d) < 2 ^ m * 6 ^ r := by
        rw [pow_add]
        apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos m)
        dsimp only [d]
        interval_cases r <;> decide
      have hbits : 2 < (2 ^ m * 6 ^ r).bitIndices.length := by
        rw [Nat.bitIndices_two_pow_mul, List.length_map]
        interval_cases r <;> decide
      have hbound := logb_two_add_one_le _ (dvd_mul_of_dvd_right heven _)
        ((Nat.two_pow_pos _).trans hlo) (by
          rintro ⟨a, b, _, heq⟩
          rw [heq] at hbits
          exact hbits.not_ge (by simpa using length_bitIndices_sum_two_pow_le [a, b]))
      have hcost := add_succ_le_complexityL_of_logb_two (c := 1) hlo (by simpa using hbound)
      dsimp only [d] at hcost
      omega
    · let d := 3 * r - 3
      have hcost := le_complexityL_two_pow_mul_of_four_lt_bitIndices_length m d (6 ^ r) heven
        (by dsimp only [d]; interval_cases r <;> decide) (by interval_cases r <;> decide)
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
  refine ⟨?_, complexityL_two_pow_mul_pow_le_of_canBuild canBuild_six m r (by omega)⟩
  let d := 3 * r - 4
  have heven : 2 ∣ (6 : ℕ) ^ r := dvd_pow (by decide) (by omega)
  have hcost := le_complexityL_two_pow_mul_of_four_lt_bitIndices_length m d (6 ^ r) heven
    (by dsimp only [d]; interval_cases r <;> decide) (by interval_cases r <;> decide)
  dsimp only [d] at hcost
  omega

end MathlibExt.NumberTheory.TwoComplexityWanted
