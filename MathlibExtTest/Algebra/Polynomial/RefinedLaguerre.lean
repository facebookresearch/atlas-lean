/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.RefinedLaguerre
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace RefinedLaguerreTest
open Polynomial
private noncomputable abbrev gap (p : ℝ[X]) (x : ℝ) :=
  ((p.natDegree : ℝ) - 1) * (p.derivative.eval x) ^ 2 -
    p.natDegree * p.eval x * p.derivative.derivative.eval x

-- Equality at a multiple root is local: the same cubic is strict at its simple root
-- and at the nonroot 0. No division by a vanishing polynomial evaluation is hidden here.
example : let p : ℝ[X] := (X - C 1) ^ 2 * (X - C (-2))
    gap p 1 = 0 ∧ gap p (-2) = 162 ∧ gap p 0 = 18 := by
  let p : ℝ[X] := (X - C 1) ^ 2 * (X - C (-2))
  have deg : p.natDegree = 3 := by
    change ((X - C (1 : ℝ)) ^ 2 * (X - C (-2))).natDegree = 3
    rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _), natDegree_pow,
      natDegree_X_sub_C, natDegree_X_sub_C]
  change gap p 1 = 0 ∧ gap p (-2) = 162 ∧ gap p 0 = 18
  simp only [gap, deg]
  norm_num [p, derivative_mul, derivative_pow]

-- The second equality case is global, including away from the root, for a nonmonic polynomial.
example (x : ℝ) : let p : ℝ[X] := C (-3) * (X - C 1) ^ 4
    gap p x = 0 := by
  let p : ℝ[X] := C (-3) * (X - C 1) ^ 4
  have sp : p.Splits := (Splits.C _).mul ((Splits.X_sub_C _).pow _)
  have deg : p.natDegree = 4 := by
    rw [show p.natDegree = ((X - C (1 : ℝ)) ^ 4).natDegree from natDegree_C_mul (by norm_num)]
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  apply (refined_laguerre_nonneg_and_eq_zero_iff p (by omega) sp x).2.mpr
  right; refine ⟨1, fun r hr ↦ ?_⟩
  change r ∈ (C (-3 : ℝ) * (X - C 1) ^ 4).roots at hr
  rw [roots_C_mul _ (by norm_num : (-3 : ℝ) ≠ 0), roots_pow, roots_X_sub_C] at hr
  simpa using hr

end RefinedLaguerreTest
