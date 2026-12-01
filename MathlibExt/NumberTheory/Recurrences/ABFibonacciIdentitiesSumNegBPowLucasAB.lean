/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import MathlibExt.NumberTheory.Recurrences.ABFibonacciIdentities
import Mathlib.Tactic.Ring

/-!
# Sums of (a, b)-Lucas numbers weighted by powers of `-b`

Each `(a, b)`-Lucas number is a combination of two consecutive `(a, b)`-Fibonacci numbers,
`L_{m+1} = F_{m+2} + b F_m`. Adding the next term to a sum weighted by powers of `-b` multiplies the
old sum by `-b`, so both sums follow by induction on the number of terms.

## References

* Emil Daniel Schwab, *Fibonacci Numbers via Dirichlet Convolution and Lucas Numbers via Unitary
  Convolution*, Journal of Integer Sequences 28 (2025), Article 25.1.7, Theorem 5(a).
  <https://cs.uwaterloo.ca/journals/JIS/VOL28/Schwab/schwab3.html>
-/

@[expose] public section

namespace MathlibExt.NumberTheory.Recurrences.ABFibonacciIdentitiesWanted

/-- A Lucas number is `F_{m+2} + b F_m`. -/
private theorem lucasAB_succ_eq (a b : ℂ) (m : ℕ) :
    lucasAB a b (m + 1) = fibAB a b (m + 2) + b * fibAB a b m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [fibAB_add_two]
  | one =>
    simp [fibAB_add_two, lucasAB_add_two]
    ring
  | more n ih1 ih2 =>
    rw [lucasAB_add_two, ih2, ih1, fibAB_add_two a b (n + 2), fibAB_add_two a b n]
    ring

/-- Adding a term to a sum weighted by powers of `-b` multiplies the old sum by `-b`. -/
private theorem sum_range_succ_neg_pow (b : ℂ) (f : ℕ → ℂ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 2), (-b) ^ (n + 1 - i) * f i =
      (-b) * ∑ i ∈ Finset.range (n + 1), (-b) ^ (n - i) * f i + f (n + 1) := by
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ]
    ring
  · simp

/-- **Sums of (a, b)-Lucas numbers weighted by powers of -b.** Let $a, b$ be complex numbers
with $b \ne 0$, and let $(F_n)$ and $(L_n)$ be the $(a, b)$-Fibonacci and $(a, b)$-Lucas
numbers. Then for every integer $n \ge 0$,
$$\sum_{i=0}^{n} (-b)^{n-i} L_{2i+1} = F_{2n+2}
\quad\text{and}\quad \sum_{i=0}^{n} (-b)^{n-i} L_{2i} = F_{2n+1} + (-b)^n.$$

Source: Emil Daniel Schwab, "Fibonacci Numbers
via Dirichlet Convolution and Lucas Numbers via
Unitary Convolution", Theorem 5(a). -/
public theorem sum_neg_b_pow_lucasAB (a b : ℂ) (hb : b ≠ 0)
    (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1),
        (-b) ^ (n - i) * lucasAB a b (2 * i + 1) =
      fibAB a b (2 * n + 2)) ∧
    (∑ i ∈ Finset.range (n + 1),
        (-b) ^ (n - i) * lucasAB a b (2 * i) =
      fibAB a b (2 * n + 1) + (-b) ^ n) := by
  have _ : b ≠ 0 := hb
  induction n with
  | zero => norm_num [fibAB_add_two]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [sum_range_succ_neg_pow b (fun i => lucasAB a b (2 * i + 1)) n, h1,
        show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by ring, lucasAB_succ_eq,
        show 2 * (n + 1) + 2 = 2 * n + 2 + 2 by ring]
      ring
    · rw [sum_range_succ_neg_pow b (fun i => lucasAB a b (2 * i)) n, h2,
        show 2 * (n + 1) = (2 * n + 1) + 1 by ring, lucasAB_succ_eq,
        show 2 * n + 1 + 1 + 1 = 2 * n + 1 + 2 by ring]
      ring

end MathlibExt.NumberTheory.Recurrences.ABFibonacciIdentitiesWanted
