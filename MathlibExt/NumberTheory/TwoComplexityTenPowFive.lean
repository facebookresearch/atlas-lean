/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TwoComplexityLowerBound
import MathlibExt.NumberTheory.TwoComplexityBinaryExclusions

/-!
# Bounds for the 2-complexity of $2^m \cdot 10^5$

For every natural number $m$, the 2-complexity of $2^m \cdot 10^5$ is between $m + 19$ and
$m + 20$. The upper bound multiplies five four-copy expressions for $10$ and scales by $2^m$.
For the lower bound, $10^5$ has six set bits, and scaling by $2^m$ preserves that count.
This rules out the exceptional forms in the logarithmic lower bound.

## References

* Pengcheng Zhang, *The 2-Complexity of Even Positive Integers*, INTEGERS 24 (2024),
  Article A109, pp. 1–11, Proposition 6 and Theorem 2, using Corollary 4.
  <https://math.colgate.edu/~integers/y109/y109.pdf>
* ATLAS: `MathlibExt.NumberTheory.TwoComplexityLowerBound` (`logb_two_add_two_le`).
-/

set_option autoImplicit false

namespace MathlibExt.NumberTheory.TwoComplexityWanted

/-- **Bounds for the 2-complexity of $2^m \cdot 10^5$.** Write $\|n\|_2$ for the $2$-complexity
of $n$. For every natural number $m$, one has $m + 19 \le \|2^m \cdot 10^5\|_2 \le m + 20$.

Source: Pengcheng Zhang, "The 2-Complexity of Even Positive
Integers", Proposition 6 and Theorem 2. -/
public theorem complexityL_two_pow_mul_ten_pow_five_bounds
    (m : ℕ) :
    m + 19 ≤ complexityL 2 (2 ^ m * 10 ^ 5) ∧
      complexityL 2 (2 ^ m * 10 ^ 5) ≤ m + 20 := by
  constructor
  · let n : ℕ := 2 ^ m * 10 ^ 5
    have hlo : 2 ^ (m + 16) < n := by
      dsimp only [n]
      rw [pow_add]
      exact Nat.mul_lt_mul_of_pos_left (by decide) (Nat.two_pow_pos m)
    have hhi : n ≤ 2 ^ (m + 16 + 1) := by
      dsimp only [n]
      rw [add_assoc, pow_add]
      exact Nat.mul_le_mul_left _ (by decide)
    have hbits : 4 < n.bitIndices.length := by
      dsimp only [n]
      rw [Nat.bitIndices_two_pow_mul, List.length_map]
      decide
    obtain ⟨hpow, hform⟩ := not_twoComplexity_forms_of_four_lt_bitIndices_length hbits
    have heven : 2 ∣ n := dvd_mul_of_dvd_right (by decide : 2 ∣ (10 : ℕ) ^ 5) _
    have hlower := logb_two_add_two_le (m + 16) n heven (by omega) hlo hhi hpow hform
    have hlog : ((m + 16 : ℕ) : ℝ) < Real.logb 2 n := by
      calc
        _ = Real.logb 2 ((2 : ℝ) ^ (m + 16)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
        _ < _ := Real.logb_lt_logb (by norm_num) (by positivity) (by exact_mod_cast hlo)
    have hreal : (m : ℝ) + 18 < (complexityL 2 n : ℝ) := by
      push_cast at hlog
      linarith only [hlog, hlower]
    exact (show m + 18 < complexityL 2 n by exact_mod_cast hreal)
  · have h10 : CanBuild 2 4 10 :=
      (CanBuild.base.mul (CanBuild.base.mul CanBuild.base)).add CanBuild.base
    have h100 := h10.mul h10
    have h100000 : CanBuild 2 20 (10 ^ 5) := (h100.mul h100).mul h10
    apply complexityL_min_le
    cases m with
    | zero => simpa only [pow_zero, one_mul] using h100000
    | succ m => exact (canBuild_max 2 (m + 1) (by decide) (by omega)).1.mul h100000

end MathlibExt.NumberTheory.TwoComplexityWanted
