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
import MathlibExt.NumberTheory.TwoComplexityLowerBound

/-!
# Binary exclusions for 2-complexity

Each of the exceptional forms in Zhang's Corollary 4 is a sum of at most four powers of two.
Adding a single power of two increases the number of set bits by at most one: it can carry
through existing set bits. Thus the exclusion also works when exponents coincide. In particular,
for a positive even number with at least five distinct powers in its binary expansion, the
2-complexity is at least its real base-2 logarithm plus two.

## References

* Pengcheng Zhang, *The 2-Complexity of Even Positive Integers*, INTEGERS 24 (2024),
  Article A109, pp. 1–11, Corollaries 3 and 4 (the five-power clause is in Corollary 4, p. 9).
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

end MathlibExt.NumberTheory.TwoComplexityWanted
