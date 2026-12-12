/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Hypercontractivity.SmallSetExpansion
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Real StatMech.Probability
open scoped BigOperators

/-- **A degree cutoff controls the second norm by any absolute norm strictly above one.**
For $1<p\le2$, a real cube score of degree at most $k$ has $p$-norm at least
$(\sqrt{p-1})^k$ times its second norm. In particular, if the score is an indicator with
positive density $a$, then $a^{2/p-1}\ge(p-1)^k$. No bound at the singular endpoint is
asserted.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 9.14(a), p. 272, asks for a lower-norm comparison for
degree-bounded cube scores. The estimate with factor (1/√(p−1))^k is proved here for 1<p≤2,
together with a density lower bound for nonzero indicators for 1<p<2. No finite endpoint
estimate at p=1 is claimed. -/
theorem low_degree_lower_norm_comparison {n : ℕ} (f : BoolCube n → ℝ) (k : ℕ)
    (deg : ∀ S : Finset (Fin n), k < S.card → boolFourierCoeff n f S = 0)
    (p : ℝ) (hp : 1 < p) (h2 : p ≤ 2) :
    (sqrt (p-1))^k*bnt_qnorm 2 f ≤ bnt_qnorm p f ∧
      ((∀ x,f x=0 ∨ f x=1) → 0<(𝔼 x,f x) → (p-1)^k ≤ (𝔼 x,f x)^(2/p-1)) := by
  classical
  let r := p-1
  have rp : 0<r := sub_pos.mpr hp
  have r1 : r ≤ 1 := by dsimp [r]; linarith
  have lower : r^k*(𝔼 x,f x^2) ≤ boolNoiseStab r f := by
    rw [expect_sq_eq_sum_boolFourierCoeff_sq,mul_sum,boolNoiseStab_eq_sum]; apply sum_le_sum
    intro S _; by_cases le : S.card ≤ k
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one rp.le r1 le) (sq_nonneg _)
    · simp [deg S (lt_of_not_ge le)]
  have pr : 1+r=p := by dsimp [r]; ring
  have ub := boolNoiseStab_le_bnt_qnorm_sq rp.le r1 f; rw [pr] at ub
  constructor
  · have e := lower.trans ub; rw [←bnt_qnorm_two_sq,←sq_sqrt rp.le] at e
    apply (sq_le_sq₀ (mul_nonneg (pow_nonneg (sqrt_nonneg _) _) (bnt_qnorm_nonneg ..))
      (bnt_qnorm_nonneg ..)).mp
    rw [mul_pow,pow_right_comm]; exact e
  · intro ind pos; have e := lower.trans (boolNoiseStab_le_rpow_of_indicator rp.le r1 ind)
    have sqf x : f x^2=f x := by rcases ind x with h|h <;> simp [h]
    simp_rw [sqf,pr] at e; rw [rpow_sub pos,rpow_one]; exact (le_div_iff₀ pos).mpr e

end BooleanCube
