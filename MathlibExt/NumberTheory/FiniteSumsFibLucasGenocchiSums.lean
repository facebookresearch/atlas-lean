/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FiniteSumsFibLucasAddFibBetaPowEqSumGenLucasCoeff
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Corrected Genocchi–Lucas coefficient sums

The coefficient identity already established from exponential generating series reduces both
sums to the binomial theorem. These are Corollaries 13 and 14 of Bensaci, Boumahdi and Khaldi,
*Finite Sums Involving Fibonacci and Lucas Numbers*, Journal of Integer Sequences 27 (2024),
Article 24.7.2, in their corrected forms.
-/

namespace MathlibExt.NumberTheory.FiniteSumsFibLucasWanted

open MetaMathlibExt

@[expose] public section

/-- **A weighted sum of the corrected Genocchi–Lucas coefficients.** Let $G_k$ be the Genocchi
numbers and $L_n$ the Lucas numbers, and for each natural number $n$ let
$$c_n = \sum_{k=0}^{n} \sqrt{5}^{\,k} \binom{n}{k} G_k \frac{L_{n-k+1}}{n-k+1} +
2\sqrt{5}^{\,n+1} \frac{G_{n+1}}{n+1}.$$
For every natural number $m$,
$$\sum_{n=0}^{m} \left(\frac{2}{\sqrt{5}}\right)^{n} \binom{m}{n} c_n =
\frac{2\sqrt{5}}{\sqrt{5}^{\,m}}.$$

Expanding $c_n$ splits the left side into the paper's printed double sum
$\sum_{n,k} 2^n \sqrt{5}^{\,k-n} \binom{n}{k} \binom{m}{n} G_k \frac{L_{n-k+1}}{n-k+1}$ and a
correction term; the printed double sum alone gives the right side only for odd $m$ (at $m = 2$
it is $12\sqrt{5}/5$, not $2\sqrt{5}/5$).

Source: Fatima Zohra Bensaci, Rachid Boumahdi, and Laala
Khaldi, "Finite Sums Involving Fibonacci and Lucas Numbers",
Corollary 13. -/
theorem sum_genLucasCoeff_weighted (m : ℕ) :
    ∑ n ∈ Finset.range (m + 1),
        (2 / Real.sqrt 5) ^ n * (Nat.choose m n : ℝ) *
          genLucasCoeff n =
      2 * Real.sqrt 5 / (Real.sqrt 5) ^ m := by
  have hs : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hb : (2 / Real.sqrt 5) * fibBeta + 1 = 1 / Real.sqrt 5 := by
    unfold fibBeta
    field_simp
    ring
  calc
    _ = 2 * Real.sqrt 5 *
        ∑ n ∈ Finset.range (m + 1),
          (Nat.choose m n : ℝ) * ((2 / Real.sqrt 5) * fibBeta) ^ n * 1 ^ (m - n) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [genLucasCoeff_eq, mul_pow]
      ring
    _ = 2 * Real.sqrt 5 * (((2 / Real.sqrt 5) * fibBeta) + 1) ^ m := by
      rw [add_pow]
      congr 1
      apply Finset.sum_congr rfl
      intro n _
      ring
    _ = _ := by rw [hb, div_pow, one_pow]; ring

/-- **Genocchi–Lucas sum for powers of the conjugate golden ratio.** Let
$\beta = (1 - \sqrt{5})/2$, let $G_k$ be the Genocchi numbers and let $L_k$ be the Lucas numbers
($L_0 = 2$, $L_1 = 1$, $L_{k+2} = L_{k+1} + L_k$). For every natural number $n$,
$$\sum_{k=0}^{n} (\sqrt{5})^k \binom{n}{k} G_k \frac{L_{n-k+1}}{n-k+1} +
2 (\sqrt{5})^{n+1} \frac{G_{n+1}}{n+1} = 2 \sqrt{5} \, \beta^n.$$

This is the paper's printed identity $\sum_{k} (\sqrt{5})^{k-1} \cdots = 2 \beta^n$ multiplied by
$\sqrt{5}$, with the term $2 (\sqrt{5})^{n+1} G_{n+1}/(n+1)$ restored. The printed form holds only
for even $n \ge 2$; at $n = 1$ it gives $1$ instead of $2 \beta = 1 - \sqrt{5}$.

Source: Fatima Zohra Bensaci, Rachid Boumahdi, and Laala
Khaldi, "Finite Sums Involving Fibonacci and Lucas Numbers",
Corollary 14. -/
theorem sum_genocchi_lucas_add (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (Real.sqrt 5) ^ k *
        (Nat.choose n k : ℝ) * (genocchiNumber k : ℝ) *
        ((lucasNumber (n - k + 1) : ℝ) / (n - k + 1 : ℕ))) +
      2 * (Real.sqrt 5) ^ (n + 1) *
        ((genocchiNumber (n + 1) : ℝ) / (n + 1 : ℕ)) =
    2 * Real.sqrt 5 * fibBeta ^ n := by
  exact genLucasCoeff_eq n

end

end MathlibExt.NumberTheory.FiniteSumsFibLucasWanted
