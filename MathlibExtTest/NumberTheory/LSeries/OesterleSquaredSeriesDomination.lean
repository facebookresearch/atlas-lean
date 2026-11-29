/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleSquaredSeriesDomination

/-!
# The squared series dominates `Ψ(s + 1/2) G(U*, s + 1/2)`: API checks
-/

@[expose] public section

open MetaMathlibExt
open scoped Classical

/-- The coefficients of the dominating series are nonnegative, here at `n = 2` with `U = 3`. -/
example (ψ g : ℕ → ℂ) (z b b₀ : ℕ → ℝ) (hz : ∀ n, 0 ≤ z n) (hb₀ : ∀ n, 0 ≤ b₀ n)
    (hb₀b : ∀ n, b₀ n ≤ b n) (hψ : ∀ n, ‖ψ n‖ ≤ z n)
    (hg : ∀ n, ‖g n‖ ≤ ∑ x ∈ n.divisorsAntidiagonal, b x.1 * b x.2) :
    0 ≤ ∑ x ∈ (2 : ℕ).divisorsAntidiagonal, z x.1 *
        (∑ y ∈ x.2.divisorsAntidiagonal, b y.1 * b y.2 -
          if (x.2 : ℝ) < 3 then ∑ y ∈ x.2.divisorsAntidiagonal, b₀ y.1 * b₀ y.2 else 0) :=
  (norm_sum_mul_tail_le_sum_mul_squared_sub_deleted 3 hz hb₀ hb₀b hψ hg 2).2

/-- The tail coefficients at `n = 5` with `U = 5`: `5` is its own prime factor `≥ 5`. -/
example : (if ∃ p : ℕ, p.Prime ∧ p ∣ 5 ∧ (5 : ℝ) ≤ p then (7 : ℂ) else 0) = 7 :=
  ite_eq_left_iff.2 fun h => absurd ⟨5, Nat.prime_five, dvd_rfl, le_rfl⟩ h

#check @norm_sum_mul_tail_le_sum_mul_squared_sub_deleted
