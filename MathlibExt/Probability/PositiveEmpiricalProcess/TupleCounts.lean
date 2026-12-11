/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PositiveEmpiricalProcess.Basic

/-!
# Count multisets of tuples

Sums over tuples $y \in \Omega^n$ weighted by $\prod_j \mu(y_j)$ of a function of the count
multiset of $y$ are sums over multisets weighted by the multinomial mass. Splitting a tuple of
length $K N$ into $K$ blocks of length $N$ bounds such a sum for a subadditive function.
-/

open Finset
open scoped NNReal Nat

namespace MathlibExt.PositiveEmpiricalProcess

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The count multiset of a tuple of length $n$ has size $n$. -/
public theorem sum_count {n : ℕ} (y : Fin n → Ω) : ∑ x, count y x = n := by
  sorry

/-- Summing $g$ against the count multiset of $y$ is summing $g$ along $y$. -/
public theorem sum_count_mul {R : Type*} [CommSemiring R] {n : ℕ} (y : Fin n → Ω) (g : Ω → R) :
    ∑ x, (count y x : R) * g x = ∑ j, g (y j) := by
  sorry

/-- A sum over tuples of a function of their count multiset is a sum over multisets of size $n$
weighted by the multinomial mass. -/
public theorem sum_prod_mul_eq_sum_multinomialMass (μ : Ω → ℝ) (n : ℕ) (F : (Ω → ℕ) → ℝ) :
    ∑ y : Fin n → Ω, (∏ j, μ (y j)) * F (count y) =
      ∑ W ∈ piAntidiag univ n, multinomialMass μ n W * F W := by
  sorry

/-- The multinomial masses of the multisets of size $n$ sum to $(\sum_x \mu(x))^n$. -/
public theorem sum_multinomialMass (μ : Ω → ℝ) (n : ℕ) :
    ∑ W ∈ piAntidiag univ n, multinomialMass μ n W = (∑ x, μ x) ^ n := by
  sorry

omit [DecidableEq Ω] in
/-- Multinomial masses of nonnegative weights are nonnegative. -/
public theorem multinomialMass_nonneg {μ : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x) (n : ℕ) (W : Ω → ℕ) :
    0 ≤ multinomialMass μ n W := by
  sorry

/-- For a probability vector $\mu$ and a nonnegative subadditive function $F$ of multisets, the
$\mu$-average of $F$ over count multisets of tuples of length $K N$ is at most $K$ times the
average over tuples of length $N$. -/
public theorem sum_prod_mul_count_le_mul {μ : Ω → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (F : (Ω → ℕ) → ℝ) (hF0 : ∀ W, 0 ≤ F W) (hF : ∀ A B, F (A + B) ≤ F A + F B) (K N : ℕ) :
    ∑ y : Fin (K * N) → Ω, (∏ j, μ (y j)) * F (count y) ≤
      K * ∑ y : Fin N → Ω, (∏ j, μ (y j)) * F (count y) := by
  sorry

omit [DecidableEq Ω] in
/-- The score is subadditive in the multiset. -/
public theorem score_add_le (Λ : Finset (Ω → ℝ≥0)) (A B : Ω → ℕ) :
    score Λ (A + B) ≤ score Λ A + score Λ B := by
  sorry

end MathlibExt.PositiveEmpiricalProcess
