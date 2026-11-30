/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.BitIndices
public import MathlibExt.NumberTheory.TwoComplexity

/-!
# Binary exclusions for 2-complexity

Each of the exceptional forms in Zhang's Corollary 4 is a sum of at most four powers of two.
Adding a single power of two increases the number of set bits by at most one: it can carry
through existing set bits. Thus the exclusion also works when exponents coincide.

## References

* Pengcheng Zhang, *The 2-Complexity of Even Positive Integers*, INTEGERS 24 (2024),
  Article A109, pp. 1–11, Corollaries 3 and 4.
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

end MathlibExt.NumberTheory.TwoComplexityWanted
