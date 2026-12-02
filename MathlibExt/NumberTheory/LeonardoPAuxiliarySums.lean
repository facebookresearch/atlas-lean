/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LeonardoPCompanionQPowApply
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Stride sums and convolution for Leonardo auxiliary sequences

The Fibonacci difference formula telescopes on each residue class modulo p. Evaluating the
established companion-matrix identity at its first entry gives the general convolution.
Source: Kuhapatanakul and Ruankong, *On Generalized Leonardo p-Numbers*, Journal of Integer
Sequences 27 (2024), Article24.4.6, Corollaries6and11.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.LeonardoPWanted

open Finset

/-- **The sequence $A_p$ as a sum of Fibonacci $p$-numbers.** For natural numbers $p$, $j$ and $m$
with $j < p$, the auxiliary sequence $A_p$ and the Fibonacci $p$-numbers $F_p$ satisfy
$A_p(mp + j) = \sum_{i=0}^{m} F_p(ip + j)$.

Source: "On Generalized Leonardo `p`-Numbers", Journal
of Integer Sequences 27 (2024), Article 24.4.6,
Corollary 6. -/
theorem seqAZ_eq_sum_fibonacciP (p j m : ℕ) (hp : 1 ≤ p)
    (hj : j < p) :
    seqAZ p ((m * p + j : ℕ) : ℤ) =
      ∑ i ∈ Finset.range (m + 1), (MetaMathlibExt.fibonacciP p (i * p + j) : ℤ) := by
  induction m with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add, sum_range_one]
    by_cases hj0 : j = 0
    · subst j
      simp [seqAZ_of_mem_zero p 0 (by omega) le_rfl]
    · rw [seqAZ_of_mem_one p j (by omega) (by omega),
        MetaMathlibExt.fibonacciP_eq_one p j (by omega) (by omega)]
      rfl
  | succ m ih =>
    rw [sum_range_succ, ← ih]
    have hf := fibonacciP_eq_seqAZ_sub p ((m + 1) * p + j) hp (by nlinarith)
    have he : (((m + 1) * p + j : ℕ) : ℤ) - p = ((m * p + j : ℕ) : ℤ) := by
      push_cast
      ring
    rw [he] at hf
    omega

end MathlibExt.NumberTheory.LeonardoPWanted
