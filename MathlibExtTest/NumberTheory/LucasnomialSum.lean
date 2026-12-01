/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LucasnomialSum
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.lucasnomial_succ_eq_sum_lucasPolytopic

-- The double root 1 removes all weights and recovers the usual column sum.
example (P : LucasParameters) (hs : P.s = 2) (ht : P.t = -1) (n d : ℕ) (hn : 1 ≤ n) :
    lucasnomial P (n + d) (d + 1) =
      ∑ k ∈ Finset.Icc 1 n, lucasnomial P (k + d - 1) d := by
  simpa using (lucasnomial_succ_eq_sum_lucasPolytopic P 1 1
    (by norm_num [hs]) (by norm_num [ht]) n d hn).1

-- At degree zero, reversing the roots gives the same quadratic for the third bracket.
example (P : LucasParameters) (x y : ℝ) (hs : x + y = P.s) (ht : x * y = -P.t) :
    lucasnomial P 3 1 = y ^ 2 + y * x + x ^ 2 := by
  have h := (lucasnomial_succ_eq_sum_lucasPolytopic P x y hs ht 3 0 (by decide)).2
  have hzero (n : ℕ) : lucasnomial P n 0 = 1 := by
    rw [lucasnomial_of_le P (Nat.zero_le n)]
    simp [lucasFactorial_ne_zero]
  rw [show Finset.Icc 1 3 = {1, 2, 3} by decide] at h
  simpa [Finset.sum_insert, hzero, add_assoc] using h

#print axioms MetaMathlibExt.lucasnomial_succ_eq_sum_lucasPolytopic

end MetaMathlibExt.lucasnomial_succ_eq_sum_lucasPolytopic

namespace MathlibExtTest.NumberTheory.LucasnomialSum

open MetaMathlibExt

-- The Jacobsthal parameters have roots 2 and -1 and strictly positive brackets
-- at every positive index. Prove that from the auxiliary bracket recurrence.
private theorem jacobsthalBracket_pos (n : ℕ) :
    0 ≤ lucasBracketAux 1 2 n ∧ 0 < lucasBracketAux 1 2 (n + 1) := by
  have h := lucasBracketAux_recurrence 1 2
  induction n with
  | zero => rw [h.1, h.2.1]; norm_num
  | succ n ih =>
    refine ⟨ih.2.le, ?_⟩
    rw [h.2.2 n, one_mul]
    exact add_pos_of_pos_of_nonneg ih.2 (mul_nonneg (by norm_num) ih.1)

private noncomputable def jacobsthalParameters : LucasParameters where
  s := 1
  t := 2
  s_ne_zero := by norm_num
  t_ne_zero := by norm_num
  bracket_ne_zero := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact (jacobsthalBracket_pos m).2.ne'

private theorem jacobsthal_s : jacobsthalParameters.s = 1 := rfl
private theorem jacobsthal_t : jacobsthalParameters.t = 2 := rfl

-- At n = 2 the recurrence, mixed-root expression and weighted sum give
-- 3, 5 and 3, respectively. Compute each side without the theorem under test.
example :
    lucasnomial jacobsthalParameters 3 2 =
      jacobsthalParameters.t * lucasnomial jacobsthalParameters 2 2 +
        lucasBracket jacobsthalParameters 2 ^ 2 ∧
    (-1 : ℝ) * lucasnomial jacobsthalParameters 3 2 + 2 ^ 3 * lucasnomial jacobsthalParameters 2 2 =
      (2 ^ 2 + (-1 : ℝ) ^ 2) / lucasBracket jacobsthalParameters 2 *
        lucasBracket jacobsthalParameters 2 ^ 2 ∧
    lucasnomial jacobsthalParameters 3 2 =
      ∑ k ∈ Finset.Icc 1 2, jacobsthalParameters.t ^ (2 - k) * lucasBracket jacobsthalParameters k ^ 2 := by
  have hs : (2 : ℝ) + -1 = jacobsthalParameters.s := by norm_num [jacobsthal_s]
  have ht : (2 : ℝ) * -1 = -jacobsthalParameters.t := by norm_num [jacobsthal_t]
  have h₁ := (lucasBracket_zero_one jacobsthalParameters).2
  have h₂ : lucasBracket jacobsthalParameters 2 = 1 := by
    rw [lucasBracket_succ_of_roots jacobsthalParameters hs ht 1, h₁]
    norm_num
  have h₃ : lucasBracket jacobsthalParameters 3 = 3 := by
    rw [lucasBracket_succ_of_roots jacobsthalParameters hs ht 2, h₂]
    norm_num
  have c₂ : lucasnomial jacobsthalParameters 2 2 = 1 := by
    rw [lucasnomial_of_le jacobsthalParameters (n := 2) (k := 2) (by decide),
      lucasFactorial_succ jacobsthalParameters 1, lucasFactorial_succ jacobsthalParameters 0]
    norm_num [h₁, h₂]
  have c₃ : lucasnomial jacobsthalParameters 3 2 = 3 := by
    rw [lucasnomial_of_le jacobsthalParameters (n := 3) (k := 2) (by decide),
      lucasFactorial_succ jacobsthalParameters 2, lucasFactorial_succ jacobsthalParameters 1,
      lucasFactorial_succ jacobsthalParameters 0]
    norm_num [h₁, h₂, h₃]
  rw [show Finset.Icc 1 2 = {1, 2} by decide]
  norm_num [jacobsthal_t, c₂, c₃, h₁, h₂, Finset.sum_insert]

example : lucasnomial jacobsthalParameters 3 2 =
    ∑ k ∈ Finset.Icc 1 2, jacobsthalParameters.t ^ (2 - k) * lucasBracket jacobsthalParameters k ^ 2 :=
  (lucasTriangular_identities jacobsthalParameters 2 (-1)
    (by norm_num [jacobsthal_s]) (by norm_num [jacobsthal_t])).2.2 2

end MathlibExtTest.NumberTheory.LucasnomialSum
