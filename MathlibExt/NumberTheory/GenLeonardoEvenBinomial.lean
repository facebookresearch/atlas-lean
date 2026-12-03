/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import MathlibExt.NumberTheory.GenLeonardo
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.GenLeonardoRecurrence

/-!
# Even-order binomial sums of generalized Leonardo numbers

Two successive Pascal expansions turn the step-two binomial sum of a Fibonacci recurrence
into five times the previous even-order sum, shifted by two indices.
-/

namespace MetaMathlibExt

private def strideSum (A : ℕ → ℤ) (n r : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℤ) * A (2 * i + r)

private theorem strideSum_succ (A : ℕ → ℤ) (n r : ℕ) :
    strideSum A (n + 1) r = strideSum A n r + strideSum A n (r + 2) := by
  simpa only [strideSum, Nat.mul_succ, Nat.add_assoc, Nat.add_comm 2 r] using
    Finset.sum_choose_succ_mul (fun i _ => A (2 * i + r)) n

private theorem strideSum_even (A : ℕ → ℤ) (hA : ∀ n, A (n + 2) = A (n + 1) + A n)
    (m r : ℕ) : strideSum A (2 * m) r = 5 ^ m * A (2 * m + r) := by
  induction m generalizing r with
  | zero => simp [strideSum]
  | succ m ih =>
    rw [Nat.mul_succ, strideSum_succ A (2 * m + 1), strideSum_succ, strideSum_succ,
      ih, ih, ih, pow_succ]
    let n := 2 * m + r
    have h : A (n + 4) + 2 * A (n + 2) + A n = 5 * A (n + 2) := by
      linear_combination hA (n + 2) + hA (n + 1) - hA n
    simp only [← Nat.add_assoc] at *
    rw [show 2 * m + 2 + r = n + 2 by dsimp [n]; omega]
    change 5 ^ m * A n + 5 ^ m * A (n + 2) +
      (5 ^ m * A (n + 2) + 5 ^ m * A (n + 4)) = _
    linear_combination (5 : ℤ) ^ m * h

private theorem affine_even (A : ℕ → ℤ) (c : ℤ)
    (hA : ∀ n, A (n + 2) = A (n + 1) + A n + c) (m r : ℕ) :
    strideSum A (2 * m) r = 5 ^ m * A (2 * m + r) + c * (5 ^ m - 2 ^ (2 * m)) := by
  have h := strideSum_even (fun n => A n + c) (fun n => by rw [hA n]; ring) m r
  have row : ∑ i ∈ Finset.range (2 * m + 1), (Nat.choose (2 * m) i : ℤ) = 2 ^ (2 * m) := by
    exact_mod_cast Nat.sum_range_choose (2 * m)
  simp only [strideSum, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, row] at h
  unfold strideSum
  linear_combination h

/-- **Even-order binomial identities for generalized Leonardo numbers.** Let $k$ be an integer,
and let $L_{k,n}$ and $M_{k,n}$ denote the generalized Leonardo numbers and the dual generalized
Leonardo numbers. For all natural numbers $m$ and $r$,
$$\sum_{i=0}^{2m} \binom{2m}{i} L_{k,2i+r} = 5^m L_{k,2m+r} + k\,(5^m - 2^{2m})$$
and
$$\sum_{i=0}^{2m} \binom{2m}{i} M_{k,2i+r} = 5^m M_{k,2m+r} + 2k\,(5^m - 2^{2m}).$$

The paper's Theorem 3.2 also states identities of odd order $n$; as printed they are false (at
$k = n = 1$, $r = 0$ the first odd identity reads $4 = 6$).

Source: Kuhapatanakul, *Note on the Generalized Leonardo Numbers*, Fibonacci
Quarterly (2024), Theorem 3.2, even case
(`fq-2024-kuhapatanakul05292024-thm-3.2`). -/
public theorem genLeonardo_binomial_sum_two_mul (k : ℤ) (m r : ℕ) :
    (∑ i ∈ Finset.range (2 * m + 1),
        (Nat.choose (2 * m) i : ℤ) * genLeonardo k (2 * i + r)
      = 5 ^ m * genLeonardo k (2 * m + r) + k * (5 ^ m - 2 ^ (2 * m))) ∧
    (∑ i ∈ Finset.range (2 * m + 1),
        (Nat.choose (2 * m) i : ℤ) * genLeonardoCompanion k (2 * i + r)
      = 5 ^ m * genLeonardoCompanion k (2 * m + r) + 2 * k * (5 ^ m - 2 ^ (2 * m))) :=
  ⟨affine_even _ _ (genLeonardo_rec k) m r, affine_even _ _ (genLeonardoCompanion_rec k) m r⟩

end MetaMathlibExt
