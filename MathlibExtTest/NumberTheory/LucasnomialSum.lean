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

-- Positive coefficients give positive brackets at every positive index.
private theorem bracketAux_nonneg_and_succ_pos (s t : ℝ) (hs : 0 < s) (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ lucasBracketAux s t n ∧ 0 < lucasBracketAux s t (n + 1) := by
  have h := lucasBracketAux_recurrence s t
  induction n with
  | zero => rw [h.1, h.2.1]; norm_num
  | succ n ih =>
    refine ⟨ih.2.le, ?_⟩
    rw [h.2.2 n]
    exact add_pos_of_pos_of_nonneg (mul_pos hs ih.2) (mul_nonneg ht ih.1)

private noncomputable def positiveLucasParameters (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    LucasParameters where
  s := s
  t := t
  s_ne_zero := hs.ne'
  t_ne_zero := ht.ne'
  bracket_ne_zero := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact (bracketAux_nonneg_and_succ_pos s t hs ht.le m).2.ne'

private noncomputable def jacobsthalParameters : LucasParameters :=
  positiveLucasParameters 1 2 (by norm_num) (by norm_num)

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

private noncomputable def denominatorParameters : LucasParameters :=
  positiveLucasParameters 2 3 (by norm_num) (by norm_num)

-- At n = 2 the denominator is 2, not 1: omitting it gives 40 instead of 20.
example :
    (-1 : ℝ) * lucasnomial denominatorParameters 3 2 +
      3 ^ 3 * lucasnomial denominatorParameters 2 2 = 20 ∧
    (3 ^ 2 + (-1 : ℝ) ^ 2) / lucasBracket denominatorParameters 2 *
      lucasBracket denominatorParameters 2 ^ 2 = 20 := by
  have hs : (3 : ℝ) + -1 = denominatorParameters.s := by
    norm_num [denominatorParameters, positiveLucasParameters]
  have ht : (3 : ℝ) * -1 = -denominatorParameters.t := by
    norm_num [denominatorParameters, positiveLucasParameters]
  have h₁ := (lucasBracket_zero_one denominatorParameters).2
  have h₂ : lucasBracket denominatorParameters 2 = 2 := by
    rw [lucasBracket_succ_of_roots denominatorParameters hs ht 1, h₁]
    norm_num
  have h₃ : lucasBracket denominatorParameters 3 = 7 := by
    rw [lucasBracket_succ_of_roots denominatorParameters hs ht 2, h₂]
    norm_num
  have c₂ : lucasnomial denominatorParameters 2 2 = 1 := by
    rw [lucasnomial_of_le denominatorParameters (n := 2) (k := 2) (by decide),
      lucasFactorial_succ denominatorParameters 1, lucasFactorial_succ denominatorParameters 0]
    norm_num [h₁, h₂]
  have c₃ : lucasnomial denominatorParameters 3 2 = 7 := by
    rw [lucasnomial_of_le denominatorParameters (n := 3) (k := 2) (by decide),
      lucasFactorial_succ denominatorParameters 2, lucasFactorial_succ denominatorParameters 1,
      lucasFactorial_succ denominatorParameters 0]
    norm_num [h₁, h₂, h₃]
  constructor
  · norm_num [c₂, c₃]
  · norm_num [h₂]

end MathlibExtTest.NumberTheory.LucasnomialSum
