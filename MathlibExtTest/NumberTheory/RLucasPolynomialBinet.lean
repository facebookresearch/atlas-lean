/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RLucasPolynomialBinet
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MetaMathlibExt Polynomial

private theorem roots_zero_two_injective : Function.Injective (![0, 2] : Fin 2 → ℚ) := by decide +kernel

private theorem zero_two_factorization :
    (X ^ (1 + 1) - C (2 : ℚ) * X ^ 1 - C 0 : ℚ[X]) =
      ∏ k : Fin 2, (X - C (![0, 2] k)) := by
  simp [Fin.prod_univ_two]
  ring

-- The distinct-zero formula includes a simple zero characteristic root, at n=0.
example (s : ℕ) : rLucasPolynomial 1 s (2 : ℚ) 0 0 = s + 1 := by
  rw [rLucasPolynomial_eq_sum_roots (r := 1) (by decide) s 2 0 ![0, 2]
    roots_zero_two_injective zero_two_factorization]
  rw [Fin.sum_univ_two]
  norm_num
  ring

-- At positive indices the zero-root contribution vanishes for every companion type.
example (s : ℕ) : rLucasPolynomial 1 s (2 : ℚ) 0 3 = 8 := by
  rw [rLucasPolynomial_eq_sum_roots (r := 1) (by decide) s 2 0 ![0, 2]
    roots_zero_two_injective zero_two_factorization]
  rw [Fin.sum_univ_two]
  norm_num
  ring

#print axioms rLucasPolynomial_eq_sum_roots
