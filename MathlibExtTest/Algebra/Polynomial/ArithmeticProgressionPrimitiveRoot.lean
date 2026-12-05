/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.Algebra.Polynomial.ArithmeticProgressionPrimitiveRoot

open Polynomial MetaMathlibExt

-- The two elements of `ZMod 2` both give a nonzero value for the reduced quadratic.
example : Irreducible (X ^ 2 + C 3 * X + C 5 : ℤ[X]) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h : Monic (X ^ 2 + C 3 * X + C 5 : ℤ[X]) := by
    rw [add_assoc]
    apply monic_X_pow_add
    rw [degree_lt_iff_coeff_zero]
    intro n hn
    have h₀ : n ≠ 0 := by omega
    have h₁ : n ≠ 1 := by omega
    simp [coeff_X, h₀, Ne.symm h₁]
  apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ h
  have hmap : map (Int.castRingHom (ZMod 2)) (X ^ 2 + C 3 * X + C 5 : ℤ[X]) =
      (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
    have h3 : Int.castRingHom (ZMod 2) 3 = 1 := by decide
    have h5 : Int.castRingHom (ZMod 2) 5 = 1 := by decide
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
      h3, h5, C_1, one_mul]
  rw [hmap]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have hdeg : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
      apply natDegree_eq_of_le_of_coeff_ne_zero
      · apply natDegree_add_le_of_degree_le
        · apply natDegree_add_le_of_degree_le <;> simp
        · simp
      · simp only [coeff_add, coeff_X_pow, coeff_X, coeff_one]
        decide
    simp [hdeg]
  · intro x
    simp only [IsRoot.def, eval_add, eval_X_pow, eval_X, eval_one]
    fin_cases x <;> decide

-- In the same example, `2` represents `-1` modulo `3`, so its order is exactly two.
example : Irreducible (∑ i ∈ Finset.range 3, C ((1 : ℤ) + i * 2) * X ^ (2 - i)) := by
  apply arithProgPoly_irreducible_of_primitiveRoot (p := 2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  apply orderOf_eq_iff (by decide : 0 < 2) |>.mpr
  constructor
  · decide
  · intro k hk hkl
    have : k = 1 := by omega
    subst k
    decide
