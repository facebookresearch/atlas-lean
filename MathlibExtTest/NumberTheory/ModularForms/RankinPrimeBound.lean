/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.RankinPrimeBound

open MetaMathlibExt.HeckeMultiplicative MetaMathlibExt.RankinPrimeBound

-- `-log (1 - x) ≤ 2x` at `x = 0`.
example : -Real.log (1 - 0) ≤ 2 * 0 :=
  neg_log_one_sub_le le_rfl (by norm_num)

-- `-log (1 - x) ≤ 2x` at `x = 1/2`, the end of its range.
example : -Real.log (1 - 1 / 2) ≤ 2 * (1 / 2) :=
  neg_log_one_sub_le (by norm_num) le_rfl

-- The local estimate at `p = 2`, in weight `k = 1`, with `b_2 = 1` and `σ = 1`.
example : ‖(1 : ℂ)‖ ^ 2 * ((2 : ℕ) ^ (-(1 : ℝ)) : ℝ) ^ 2 ≤ ((2 : ℕ) : ℝ) ^ (-2 : ℝ) ∧
    ‖(1 : ℂ)‖ * ((2 : ℕ) : ℝ) ^ (-(1 : ℝ)) < 1 :=
  norm_sq_mul_le (k := 1) Nat.prime_two le_rfl (by simp) (by norm_num)

-- `prime_sum_bound` in weight `k = 1`, where `|b_p| = 1` (for instance `b_p = ε(p)` for a
-- Dirichlet character `ε` modulo `N`), with `c 1 ≠ 0`: the bound
-- `∑_{p ∤ N} |a_p|² p^{-σ} ≤ -log (σ - 1) + C'` for `1 < σ ≤ 2`. The data are hypotheses here.
example {a b c : ℕ → ℂ} {N : ℕ} (hc : IsHeckeRec a b N c)
    (hb : ∀ p : ℕ, p.Prime → ¬p ∣ N → ‖b p‖ = 1) (hc₁ : c 1 ≠ 0)
    (hg : ∀ σ : ℝ, 1 < σ → Summable fun n : ℕ ↦ ‖c n‖ ^ 2 * (n : ℝ) ^ (-σ))
    (hRS : ∃ C : ℝ, ∀ σ : ℝ, 1 < σ → σ ≤ 1 + 1 →
      ∑' n : ℕ, ‖c n‖ ^ 2 * (n : ℝ) ^ (-σ) ≤ C / (σ - 1)) :
    ∃ C' : ℝ, ∀ σ : ℝ, 1 < σ → σ ≤ 1 + 1 →
      ∑' p : {p : ℕ // p.Prime ∧ ¬p ∣ N}, ‖a p‖ ^ 2 * ((p : ℕ) : ℝ) ^ (-σ) ≤
        -Real.log (σ - 1) + C' := by
  have := prime_sum_bound (k := 1) le_rfl hc (fun p hp hpN ↦ by simpa using hb p hp hpN)
    one_ne_zero hc₁ (by exact_mod_cast hg) (by exact_mod_cast hRS)
  exact_mod_cast this.2
