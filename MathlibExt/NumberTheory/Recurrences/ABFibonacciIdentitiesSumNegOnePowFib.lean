/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import MathlibExt.NumberTheory.Recurrences.ABFibonacciIdentities
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Alternating sums of Fibonacci and Lucas numbers

The Fibonacci and Lucas numbers are the `(1, 1)`-Fibonacci and `(1, 1)`-Lucas numbers. They satisfy
`F_{j+2} + F_j = L_{j+1}` and `L_{j+2} + L_j = 5 F_{j+1}`. Adding the next term of each alternating
sum therefore telescopes it, so the four sums follow by induction on the number of terms.

## References

* Emil Daniel Schwab, *Fibonacci Numbers via Dirichlet Convolution and Lucas Numbers via Unitary
  Convolution*, Journal of Integer Sequences 28 (2025), Article 25.1.7, Theorem 10(b).
  <https://cs.uwaterloo.ca/journals/JIS/VOL28/Schwab/schwab3.html>
-/

@[expose] public section

namespace MathlibExt.NumberTheory.Recurrences.ABFibonacciIdentitiesWanted

/-- The Fibonacci numbers on either side of an index add up to a Lucas number. -/
private theorem fibAB_one_add_two_add (j : ℕ) :
    fibAB 1 1 (j + 2) + fibAB 1 1 j = lucasAB 1 1 (j + 1) := by
  induction j using Nat.twoStepInduction with
  | zero => norm_num [fibAB_add_two, lucasAB_add_two]
  | one => norm_num [fibAB_add_two, lucasAB_add_two]
  | more n ih1 ih2 =>
    have i1 : fibAB 1 1 (n + 2) + fibAB 1 1 n = lucasAB 1 1 (n + 1) := ih1
    have i2 : fibAB 1 1 (n + 3) + fibAB 1 1 (n + 1) = lucasAB 1 1 (n + 2) := ih2
    have f4 : fibAB 1 1 (n + 4) = 1 * fibAB 1 1 (n + 3) + 1 * fibAB 1 1 (n + 2) :=
      fibAB_add_two 1 1 (n + 2)
    have f2 := fibAB_add_two 1 1 n
    have l3 : lucasAB 1 1 (n + 3) = 1 * lucasAB 1 1 (n + 2) + 1 * lucasAB 1 1 (n + 1) :=
      lucasAB_add_two 1 1 (n + 1)
    change fibAB 1 1 (n + 4) + fibAB 1 1 (n + 2) = lucasAB 1 1 (n + 3)
    linear_combination f4 - l3 + i2 + i1 + f2

/-- The Lucas numbers on either side of an index add up to five times a Fibonacci number. -/
private theorem lucasAB_one_add_two_add (j : ℕ) :
    lucasAB 1 1 (j + 2) + lucasAB 1 1 j = 5 * fibAB 1 1 (j + 1) := by
  induction j using Nat.twoStepInduction with
  | zero => norm_num [fibAB_add_two, lucasAB_add_two]
  | one => norm_num [fibAB_add_two, lucasAB_add_two]
  | more n ih1 ih2 =>
    have i1 : lucasAB 1 1 (n + 2) + lucasAB 1 1 n = 5 * fibAB 1 1 (n + 1) := ih1
    have i2 : lucasAB 1 1 (n + 3) + lucasAB 1 1 (n + 1) = 5 * fibAB 1 1 (n + 2) := ih2
    have l4 : lucasAB 1 1 (n + 4) = 1 * lucasAB 1 1 (n + 3) + 1 * lucasAB 1 1 (n + 2) :=
      lucasAB_add_two 1 1 (n + 2)
    have l2 := lucasAB_add_two 1 1 n
    have f3 : fibAB 1 1 (n + 3) = 1 * fibAB 1 1 (n + 2) + 1 * fibAB 1 1 (n + 1) :=
      fibAB_add_two 1 1 (n + 1)
    change lucasAB 1 1 (n + 4) + lucasAB 1 1 (n + 2) = 5 * fibAB 1 1 (n + 3)
    linear_combination l4 - 5 * f3 + i2 + i1 + l2

/-- **Alternating sums of Fibonacci and Lucas numbers.** Let $(F_n)$ and $(L_n)$ be the
Fibonacci and Lucas numbers, that is, the $(1, 1)$-Fibonacci and $(1, 1)$-Lucas numbers, viewed
as complex numbers. Then for every integer $n \ge 0$,
$$\sum_{i=0}^{n} (-1)^i F_{2i} = \frac{(-1)^n L_{2n+1} - 1}{5}, \qquad
\sum_{i=0}^{n} (-1)^i L_{2i} = (-1)^n F_{2n+1} + 1,$$
$$\sum_{i=0}^{n} (-1)^i F_{2i+1} = \frac{(-1)^n L_{2n+2} + 2}{5}, \qquad
\sum_{i=0}^{n} (-1)^i L_{2i+1} = (-1)^n F_{2n+2}.$$

Source: Emil Daniel Schwab, "Fibonacci Numbers
via Dirichlet Convolution and Lucas Numbers via
Unitary Convolution", Theorem 10(b). -/
public theorem sum_neg_one_pow_fib (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (-1 : ℂ) ^ i * fibAB 1 1 (2 * i) =
      ((-1) ^ n * lucasAB 1 1 (2 * n + 1) - 1) / 5) ∧
    (∑ i ∈ Finset.range (n + 1), (-1 : ℂ) ^ i * lucasAB 1 1 (2 * i) =
      (-1) ^ n * fibAB 1 1 (2 * n + 1) + 1) ∧
    (∑ i ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ i * fibAB 1 1 (2 * i + 1) =
      ((-1) ^ n * lucasAB 1 1 (2 * n + 2) + 2) / 5) ∧
    (∑ i ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ i * lucasAB 1 1 (2 * i + 1) =
      (-1) ^ n * fibAB 1 1 (2 * n + 2)) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [fibAB_add_two, lucasAB_add_two]
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have a1 : lucasAB 1 1 (2 * n + 3) + lucasAB 1 1 (2 * n + 1) = 5 * fibAB 1 1 (2 * n + 2) :=
      lucasAB_one_add_two_add (2 * n + 1)
    have a2 : lucasAB 1 1 (2 * n + 4) + lucasAB 1 1 (2 * n + 2) = 5 * fibAB 1 1 (2 * n + 3) :=
      lucasAB_one_add_two_add (2 * n + 2)
    have b1 : fibAB 1 1 (2 * n + 3) + fibAB 1 1 (2 * n + 1) = lucasAB 1 1 (2 * n + 2) :=
      fibAB_one_add_two_add (2 * n + 1)
    have b2 : fibAB 1 1 (2 * n + 4) + fibAB 1 1 (2 * n + 2) = lucasAB 1 1 (2 * n + 3) :=
      fibAB_one_add_two_add (2 * n + 2)
    have e1 : 2 * (n + 1) = 2 * n + 2 := by ring
    have e2 : 2 * (n + 1) + 1 = 2 * n + 3 := by ring
    have e3 : 2 * (n + 1) + 2 = 2 * n + 4 := by ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.sum_range_succ, h1, e2, e1]
      linear_combination (-(-1 : ℂ) ^ (n + 1)) / 5 * a1
    · rw [Finset.sum_range_succ, h2, e2, e1]
      linear_combination (-(-1 : ℂ) ^ (n + 1)) * b1
    · rw [Finset.sum_range_succ, h3, e3, e2]
      linear_combination (-(-1 : ℂ) ^ (n + 1)) / 5 * a2
    · rw [Finset.sum_range_succ, h4, e3, e2]
      linear_combination (-(-1 : ℂ) ^ (n + 1)) * b2

end MathlibExt.NumberTheory.Recurrences.ABFibonacciIdentitiesWanted
