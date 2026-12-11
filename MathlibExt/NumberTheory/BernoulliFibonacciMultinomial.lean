/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Real.GoldenRatio
import MathlibExt.NumberTheory.FiniteSumsFibLucasMultinomial
import Mathlib.Tactic.Ring

/-!
# A multinomial Bernoulli–Fibonacci sum

Specializing the Bernoulli–Fibonacci multinomial expansion to `q = 2` and
`x = √5` gives a four-index sum equal to one.
-/

namespace MathlibExt.NumberTheory.FiniteSumsFibLucasWanted

open MetaMathlibExt

/-- **A multinomial sum of Bernoulli and Fibonacci numbers equal to one.** Let $F_n$ be the
Fibonacci numbers and let $B_k$ be the Bernoulli numbers, with $B_1 = -\tfrac{1}{2}$. For every
natural number $m$,
$$\sum_{n=0}^{m} \sum_{j_1 + j_2 + \ell_1 + \ell_2 = n} \sqrt{5}^{\,\ell_1 + \ell_2 + m - n}
\frac{n!}{j_1!\, j_2!\, \ell_1!\, \ell_2!} \binom{m}{n} B_{\ell_1} B_{\ell_2}
\frac{F_{j_1+1}}{j_1+1} \cdot \frac{F_{j_2+1}}{j_2+1} = 1,$$
where the inner sum runs over all quadruples $(j_1, j_2, \ell_1, \ell_2)$ of natural numbers with
sum $n$.

This is the case $q = 2$, $x = \sqrt{5}$ of Theorem 15, since $\sqrt{5} + 2\beta = 1$ for
$\beta = (1 - \sqrt{5})/2$. The paper's displayed multinomial coefficient omits the factors
$\ell_1!\, \ell_2!$; with that coefficient the sum at $m = 2$ is $8/3$, not $1$.

Source: Fatima Zohra Bensaci, Rachid Boumahdi, and Laala
Khaldi, "Finite Sums Involving Fibonacci and Lucas Numbers",
Corollary 17. -/
public theorem sum_bernoulli_fib_two_eq_one (m : ℕ) :
    ∑ n ∈ Finset.range (m + 1),
        ∑ jℓ ∈ (Finset.univ :
            Finset ((Fin 2 → Fin (n + 1)) ×
              (Fin 2 → Fin (n + 1)))).filter
            (fun jℓ => (∑ i, (jℓ.1 i).val) +
              (∑ i, (jℓ.2 i).val) = n),
          (Real.sqrt 5) ^ ((∑ i, (jℓ.2 i).val) + m - n) *
            ((n.factorial : ℝ) /
              ((∏ i, ((jℓ.1 i).val.factorial : ℝ)) *
                ∏ i, ((jℓ.2 i).val.factorial : ℝ))) *
            (Nat.choose m n : ℝ) *
            (∏ i, (bernoulli (jℓ.2 i).val : ℝ)) *
            (∏ i, ((Nat.fib ((jℓ.1 i).val + 1) : ℝ) /
              ((jℓ.1 i).val + 1 : ℕ))) = 1 := by
  have hbase : Real.sqrt 5 + (2 : ℝ) * fibBeta = 1 := by
    rw [fibBeta_eq_goldenConj]
    unfold Real.goldenConj
    ring
  calc
    _ = (Real.sqrt 5 + (2 : ℕ) * fibBeta) ^ m := by
      rw [add_mul_fibBeta_pow_eq_sum 2 m (by decide) (Real.sqrt 5)]
      apply Finset.sum_congr rfl
      intro n hn
      apply Finset.sum_congr rfl
      intro p _
      rw [Nat.add_sub_assoc (Finset.mem_range_succ_iff.mp hn), pow_add]
      ring
    _ = 1 := by simp [hbase]

end MathlibExt.NumberTheory.FiniteSumsFibLucasWanted
