/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TwoComplexityLowerBound
import Mathlib.Tactic.IntervalCases
import MathlibExt.NumberTheory.TwoComplexityBinaryExclusions
import MathlibExt.NumberTheory.TwoComplexityComplexityLEqAddTwoOfForm
import MathlibExt.NumberTheory.TwoComplexityComplexityLPowAddPow

/-!
# The 2-complexity of powers of ten multiplied by powers of two

For every natural number $m$ and every $1 \le r \le 4$, the 2-complexity of $2^m \cdot 10^r$
is $m + 4r$. For $r = 5$ it is between $m + 19$ and $m + 20$. The upper bounds multiply
four-copy expressions for $10$ and scale by $2^m$. The cases $r = 1, 2$ use their two- and
three-power expansions. For $3 \le r \le 5$, the binary expansion has at least five set bits,
so the exceptional forms in the logarithmic lower bound do not occur.

## References

* Pengcheng Zhang, *The 2-Complexity of Even Positive Integers*, INTEGERS 24 (2024),
  Article A109, pp. 1–11, Proposition 6 (pp. 9–10) and Theorem 2(2) (p. 2), using Lemma 3
  and Corollaries 3 and 4.
  <https://math.colgate.edu/~integers/y109/y109.pdf>
* ATLAS: `MathlibExt.NumberTheory.TwoComplexityBinaryExclusions`
  (`complexityL_two_pow_mul_pow_le_of_canBuild` and
  `le_complexityL_two_pow_mul_of_four_lt_bitIndices_length`).
-/

set_option autoImplicit false

namespace MathlibExt.NumberTheory.TwoComplexityWanted

private theorem canBuild_ten : CanBuild 2 4 10 :=
  (CanBuild.base.mul (CanBuild.base.mul CanBuild.base)).add CanBuild.base

private theorem two_pow_mul_ten_pow_interval (m r d : ℕ)
    (hlo : 2 ^ d < 10 ^ r) (hhi : 10 ^ r ≤ 2 ^ (d + 1)) :
    2 ^ (m + d) < 2 ^ m * 10 ^ r ∧ 2 ^ m * 10 ^ r ≤ 2 ^ (m + d + 1) := by
  constructor
  · rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left hlo (Nat.two_pow_pos m)
  · rw [add_assoc, pow_add]
    exact Nat.mul_le_mul_left _ hhi

/-- **The 2-complexity of $2^m \cdot 10^r$ for $1 \le r \le 4$.** Write $\|n\|_2$ for the
$2$-complexity of $n$. For all natural numbers $m$ and $r$ with $1 \le r \le 4$, one has
$\|2^m \cdot 10^r\|_2 = m + 4r$.

Source: Pengcheng Zhang, "The 2-Complexity of Even Positive
Integers", Proposition 6 and Theorem 2. -/
public theorem complexityL_two_pow_mul_ten_pow_eq (m r : ℕ)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 4) :
    complexityL 2 (2 ^ m * 10 ^ r) = m + 4 * r := by
  interval_cases r
  · have hn : 2 ^ m * 10 ^ 1 = 2 ^ (m + 3) + 2 ^ (m + 1) := by
      rw [pow_add, pow_add, ← mul_add, show (10 : ℕ) ^ 1 = 2 ^ 3 + 2 ^ 1 by decide]
    rw [hn]
    simpa only [mul_one, ← Nat.add_assoc] using
      complexityL_pow_add_pow 2 (m + 3) (m + 1) (by decide) (by omega) (by omega)
  · obtain ⟨hlo, hhi⟩ := two_pow_mul_ten_pow_interval m 2 6 (by decide) (by decide)
    have heven : 2 ∣ 2 ^ m * 10 ^ 2 := dvd_mul_of_dvd_right (by decide) _
    have hn : 2 ^ m * 10 ^ 2 = 2 ^ (m + 6) + 2 ^ (m + 5) + 2 ^ (m + 2) := by
      rw [pow_add, pow_add, pow_add, ← mul_add, ← mul_add,
        show (10 : ℕ) ^ 2 = 2 ^ 6 + 2 ^ 5 + 2 ^ 2 by decide]
    have hform : twoComplexityAddTwoForm (m + 6) (2 ^ m * 10 ^ 2) := by
      rw [hn]
      exact twoComplexityAddTwoForm_two_pow_add_two_pow_add_two_pow (by omega) (by omega) (by omega)
    simpa only [← Nat.add_assoc] using
      complexityL_eq_add_two_of_form (m + 6) _ (by omega) heven hlo hhi hform
  · exact le_antisymm (complexityL_two_pow_mul_pow_le_of_canBuild canBuild_ten m 3 (by decide))
      (le_complexityL_two_pow_mul_of_four_lt_bitIndices_length m 9 (10 ^ 3)
        (by decide) (by decide) (by decide))
  · exact le_antisymm (complexityL_two_pow_mul_pow_le_of_canBuild canBuild_ten m 4 (by decide))
      (le_complexityL_two_pow_mul_of_four_lt_bitIndices_length m 13 (10 ^ 4)
        (by decide) (by decide) (by decide))

/-- **Bounds for the 2-complexity of $2^m \cdot 10^5$.** Write $\|n\|_2$ for the $2$-complexity
of $n$. For every natural number $m$, one has $m + 19 \le \|2^m \cdot 10^5\|_2 \le m + 20$.

Source: Pengcheng Zhang, "The 2-Complexity of Even Positive
Integers", Proposition 6 and Theorem 2. -/
public theorem complexityL_two_pow_mul_ten_pow_five_bounds
    (m : ℕ) :
    m + 19 ≤ complexityL 2 (2 ^ m * 10 ^ 5) ∧
      complexityL 2 (2 ^ m * 10 ^ 5) ≤ m + 20 :=
  ⟨le_complexityL_two_pow_mul_of_four_lt_bitIndices_length m 16 (10 ^ 5)
    (by decide) (by decide) (by decide),
    complexityL_two_pow_mul_pow_le_of_canBuild canBuild_ten m 5 (by decide)⟩

end MathlibExt.NumberTheory.TwoComplexityWanted
