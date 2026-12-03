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
# Alternating sums of even-indexed `k`-Lucas numbers

At `b = 1`, each `(k, 1)`-Lucas number is the sum of the two `(k, 1)`-Fibonacci numbers on either
side of its index, `L_{m+1} = F_{m+2} + F_m`. Adding the next term of the alternating sum then
telescopes the Fibonacci terms, so the sum follows by induction on the number of terms.

## References

* Emil Daniel Schwab, *Fibonacci Numbers via Dirichlet Convolution and Lucas Numbers via Unitary
  Convolution*, Journal of Integer Sequences 28 (2025), Article 25.1.7, Corollary 9.
  <https://cs.uwaterloo.ca/journals/JIS/VOL28/Schwab/schwab3.html>
-/

@[expose] public section

namespace MathlibExt.NumberTheory.Recurrences.ABFibonacciIdentitiesWanted

/-- A `(k, 1)`-Lucas number is `F_{s+3} + F_{s+1}` at index `s + 2`. -/
private theorem lucasAB_one_add_two_eq (k : ℂ) (s : ℕ) :
    lucasAB k 1 (s + 2) = fibAB k 1 (s + 3) + fibAB k 1 (s + 1) := by
  induction s using Nat.twoStepInduction with
  | zero =>
    simp [fibAB_add_two, lucasAB_add_two]
    ring
  | one =>
    simp [fibAB_add_two, lucasAB_add_two]
    ring
  | more n ih1 ih2 =>
    rw [lucasAB_add_two, ih2, ih1, fibAB_add_two k 1 (n + 3), fibAB_add_two k 1 (n + 1)]
    ring

/-- **Alternating sums of even-indexed k-Lucas numbers.** Let $k$ be a complex number, and let
$(F_{k,n})$ and $(L_{k,n})$ be the $k$-Fibonacci and $k$-Lucas numbers, that is, the
$(k, 1)$-Fibonacci and $(k, 1)$-Lucas numbers. Then for all integers $m \ge 1$ and $n \ge 0$,
$$\sum_{i=0}^{n} (-1)^i L_{k,2(i+m)} = (-1)^n F_{k,2(n+m)+1} + F_{k,2m-1}.$$

Source: Emil Daniel Schwab, "Fibonacci Numbers
via Dirichlet Convolution and Lucas Numbers via
Unitary Convolution", Corollary 9. -/
public theorem sum_neg_one_pow_k_lucasAB (k : ℂ) (m n : ℕ)
    (hm : 1 ≤ m) :
    ∑ i ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ i * lucasAB k 1 (2 * (i + m)) =
      (-1) ^ n * fibAB k 1 (2 * (n + m) + 1) + fibAB k 1 (2 * m - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction n with
  | zero =>
    have e1 : 2 * (0 + (m + 1)) = 2 * m + 2 := by omega
    have e2 : 2 * (0 + (m + 1)) + 1 = 2 * m + 3 := by omega
    have e3 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [Finset.sum_range_one, e2, e1, e3, lucasAB_one_add_two_eq]
    ring
  | succ n ih =>
    have e1 : 2 * (n + 1 + (m + 1)) = 2 * (n + (m + 1)) + 2 := by omega
    have e2 : 2 * (n + 1 + (m + 1)) + 1 = 2 * (n + (m + 1)) + 3 := by omega
    rw [Finset.sum_range_succ, ih, e2, e1, lucasAB_one_add_two_eq]
    ring

end MathlibExt.NumberTheory.Recurrences.ABFibonacciIdentitiesWanted
