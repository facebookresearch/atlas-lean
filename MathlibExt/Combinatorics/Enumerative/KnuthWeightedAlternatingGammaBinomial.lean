/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.KnuthGammaBernstein
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A weighted alternating gamma-binomial sum

For every natural number `n` and real `v > -1`, the first identity of Adegoke's
Theorem 17 follows by specializing the gamma-binomial polynomial identity.

## References

* Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related Sums*,
  INTEGERS 26 (2026), Article A19, Theorem 17 (p. 18), first identity.
  https://math.colgate.edu/~integers/aa19/aa19.pdf
* `MathlibExt.Combinatorics.Enumerative.KnuthGammaBernstein`,
  `knuth_poly_gammaBinom_mul_pow`, supplies the polynomial identity.
-/

namespace MetaMathlibExt

open Finset

/-- **One-parameter extension of the alternating sum of $\binom{n}{k} 2^{n-2k} \binom{2k}{k}$.**
Write $\binom{u}{w} = \Gamma(u+1)/(\Gamma(w+1)\,\Gamma(u-w+1))$ for the generalized binomial
coefficient of complex numbers $u$ and $w$. For every natural number $n$ and every real
number $v > -1$, the following identity holds in $\mathbb{C}$:
$$\sum_{k=0}^{n} (-1)^k \binom{n}{k} \frac{2^n}{2^{2k}} \binom{2k+v}{(2k+v)/2}
\binom{k+v}{v/2}^{-1}
= \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} \frac{1}{2^{2k}} \binom{2k}{k}
\binom{(2k+v)/2}{k}^{-1}.$$

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 17 (`integers-2026-A19-thm-17`). -/
public theorem sum_neg_one_pow_choose_two_pow_gammaBinom (n : ℕ) (v : ℝ)
    (hv : -1 < v) :
    ∑ k ∈ range (n + 1),
        (-1) ^ k * (n.choose k : ℂ) * 2 ^ n / 2 ^ (2 * k) *
          gammaBinom (2 * k + v) ((2 * k + v) / 2) * (gammaBinom (k + v) (v / 2))⁻¹ =
      ∑ k ∈ range (n / 2 + 1),
        (n.choose (2 * k) : ℂ) / 2 ^ (2 * k) * ((2 * k).choose k : ℂ) *
          (gammaBinom ((2 * k + v) / 2) k)⁻¹ := by
  have h := knuth_poly_gammaBinom_mul_pow n v hv (2 : ℂ)
  rw [show (1 : ℂ) - 2 = -1 by norm_num] at h
  simp only [pow_mul (-1 : ℂ) 2, neg_one_sq, one_pow, mul_one] at h
  refine (sum_congr rfl fun k hk => ?_).trans h
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have hpow : (2 : ℂ) ^ n = 2 ^ (n - k) * 2 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  rw [hpow, Nat.mul_comm 2 k, pow_mul, pow_two]
  have hnz : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hnz]

end MetaMathlibExt
