/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ErdosProblem990
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Erdős Problem 990

Tests exercise argument normalization on both imaginary axes, sparse coefficient counts and
norm sums for `X ^ 3 - C 2`, the coefficient ratio for `X - C 2`, positive repeated roots on a
non-degenerate closed interval, exclusion of zero roots, and the failure of every proposed
positive constant.

Source: Alexeev, Putterman, Sawhney, Sellke, Valiant, Short proofs in combinatorics,
probability and number theory II, Theorem 5.1, https://arxiv.org/abs/2604.06609v1;
Erdos Problems #990, https://www.erdosproblems.com/990.
-/

namespace MathlibExtTest.Combinatorics.ErdosProblem990

open Polynomial MathlibExt.Combinatorics.ErdosProblem990Wanted

example : normalizedArg Complex.I = Real.pi / 2 := by
  rw [normalizedArg, Complex.arg_I, ite_eq_right (by linarith [Real.pi_pos])]

example : normalizedArg (-Complex.I) = 3 * Real.pi / 2 := by
  rw [normalizedArg, Complex.arg_neg_I, ite_eq_left (by linarith [Real.pi_pos])]
  ring

example : numNonZeroCoeffs (X ^ 3 - C (2 : ℂ)) = 2 := by
  classical
  norm_num [numNonZeroCoeffs, natDegree_X_pow_sub_C, Finset.range_add_one, Finset.filter_insert,
    Finset.filter_singleton,
    coeff_sub, coeff_X_pow, coeff_C]

example : sumAbsCoeffs (X ^ 3 - C (2 : ℂ)) = 3 := by
  norm_num [sumAbsCoeffs, natDegree_X_pow_sub_C, Finset.sum_range_succ,
    coeff_sub, coeff_X_pow, coeff_C]

example : MParam (X - C (2 : ℂ)) = 3 / Real.sqrt 2 := by
  norm_num [MParam, sumAbsCoeffs, natDegree_X_sub_C, Finset.sum_range_succ,
    coeff_sub, coeff_X, coeff_C]

example : ((X - C (2 : ℂ)) ^ 3).coeff 0 ≠ 0 ∧
    ((X - C (2 : ℂ)) ^ 3).leadingCoeff ≠ 0 ∧
    ((X - C (2 : ℂ)) ^ 3).natDegree = 3 := by
  norm_num [coeff_zero_eq_eval_zero, leadingCoeff_pow, natDegree_pow]

example : countArgsInInterval ((X - C (2 : ℂ)) ^ 3) 0 (Real.pi / 3) = 3 := by
  classical
  have harg : normalizedArg (2 : ℂ) = 0 := by
    norm_num [normalizedArg, Complex.arg_ofReal_of_nonneg]
  have hb : 0 ≤ Real.pi / 3 := by positivity
  simp [countArgsInInterval, roots_pow, roots_X_sub_C, Multiset.filter_nsmul,
    Multiset.filter_singleton, harg, hb]

example : countArgsInInterval ((X - C (2 : ℂ)) ^ 3)
    (Real.pi / 4) (Real.pi / 3) = 0 := by
  classical
  have harg : normalizedArg (2 : ℂ) = 0 := by
    norm_num [normalizedArg, Complex.arg_ofReal_of_nonneg]
  have ha : ¬Real.pi / 4 ≤ 0 := by linarith [Real.pi_pos]
  simp [countArgsInInterval, roots_pow, roots_X_sub_C, Multiset.filter_nsmul,
    Multiset.filter_singleton, harg, ha]

example : countArgsInInterval (X * (X - C (2 : ℂ)) ^ 3) 0 (Real.pi / 3) = 3 := by
  classical
  have harg : normalizedArg (2 : ℂ) = 0 := by
    norm_num [normalizedArg, Complex.arg_ofReal_of_nonneg]
  have hb : 0 ≤ Real.pi / 3 := by positivity
  have hf : (X * (X - C (2 : ℂ)) ^ 3).Monic := monic_X.mul ((monic_X_sub_C 2).pow 3)
  simp [countArgsInInterval, roots_mul hf.ne_zero, roots_pow, roots_X_sub_C,
    Multiset.filter_nsmul, Multiset.filter_singleton, harg, hb]

example (C : ℝ) (hC : 0 < C) :
    ∃ f : ℂ[X], f.coeff 0 ≠ 0 ∧ f.leadingCoeff ≠ 0 ∧
      ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 2 * Real.pi ∧
        C * Real.sqrt ((numNonZeroCoeffs f : ℝ) * Real.log (MParam f)) <
          |(countArgsInInterval f a b : ℝ) -
            (b - a) / (2 * Real.pi) * f.natDegree| := by
  classical
  by_contra h
  apply conjecture_refuted
  refine ⟨C, hC, ?_⟩
  intro f hf a b ha hab hb
  dsimp only
  by_contra hbound
  apply h
  exact ⟨f, hf.1, hf.2, a, b, ha, hab, hb, lt_of_not_ge hbound⟩

end MathlibExtTest.Combinatorics.ErdosProblem990
