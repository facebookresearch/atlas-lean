/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LeonardoPCompanionQPowApply

/-!
# Fibonacci sums along a residue class

Summing the difference $A_p(n)-A_p(n-p)=F_p(n)$ along one residue class gives the
auxiliary Leonardo sequence as a sum of Fibonacci $p$-numbers.
-/

namespace MathlibExt.NumberTheory.LeonardoPWanted

/-- **The sequence $A_p$ as a sum of Fibonacci $p$-numbers.** For natural numbers $p$, $j$ and $m$
with $j < p$, the auxiliary sequence $A_p$ and the Fibonacci $p$-numbers $F_p$ satisfy
$A_p(mp + j) = \sum_{i=0}^{m} F_p(ip + j)$.

Source: "On Generalized Leonardo `p`-Numbers", Journal
of Integer Sequences 27 (2024), Article 24.4.6,
Corollary 6. -/
public theorem seqAZ_eq_sum_fibonacciP (p j m : ℕ) (hp : 1 ≤ p)
    (hj : j < p) :
    seqAZ p ((m * p + j : ℕ) : ℤ) =
      ∑ i ∈ Finset.range (m + 1), (MetaMathlibExt.fibonacciP p (i * p + j) : ℤ) := by
  induction m with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add, Finset.sum_range_one]
    by_cases h : j = 0
    · subst j
      simp [seqAZ_of_mem_zero]
    · rw [seqAZ_of_mem_one p j (by omega) (by omega),
        MetaMathlibExt.fibonacciP_eq_one p j (by omega) hj.le]
      rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hpos : 1 ≤ (m + 1) * p + j := by rw [Nat.succ_mul]; omega
    have h := fibonacciP_eq_seqAZ_sub p ((m + 1) * p + j) hp hpos
    rw [show (((m + 1) * p + j : ℕ) : ℤ) - p = ((m * p + j : ℕ) : ℤ) by
      push_cast
      ring] at h
    omega

end MathlibExt.NumberTheory.LeonardoPWanted
