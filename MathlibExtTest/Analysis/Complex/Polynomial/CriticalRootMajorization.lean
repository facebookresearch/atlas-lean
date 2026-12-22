/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.Polynomial.CriticalRootMajorization
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring

namespace CriticalRootMajorizationTest
open Polynomial Finset

-- A nonmonic cubic with a repeated root, enumerated in non-sorted order. Both copies of 1
-- get their own column. The critical point -1 must take exactly 2/3 of its mass from -2.
example : let z : Fin 3 → ℂ := ![1, -2, 1]
    let w : Fin 2 → ℂ := ![-1, 1]
    ∃ S : Matrix (Fin 2) (Fin 3) ℝ, (∀ i j, 0 ≤ S i j) ∧
      (∀ j, ∑ i, S i j = 2 / 3) ∧ (∀ i, w i = ∑ j, (S i j : ℂ) * z j) ∧ S 0 1 = 2 / 3 := by
  classical
  let z : Fin 3 → ℂ := ![1, -2, 1]
  let w : Fin 2 → ℂ := ![-1, 1]
  let p : ℂ[X] := C 2 * ((X - C 1) * (X - C (-2)) * (X - C 1))
  have hp : p.natDegree = 3 := by
    simp only [p, natDegree_C_mul (by norm_num : (2 : ℂ) ≠ 0)]
    rw [natDegree_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _),
      natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)]; simp only [natDegree_X_sub_C]
  have hz : univ.val.map z = p.roots := by
    rw [show univ.val.map z = ({1} + {-2} + {1} : Multiset ℂ) by rfl]
    simp only [p, roots_C_mul _ (by norm_num : (2 : ℂ) ≠ 0),
      roots_mul (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))
        (X_sub_C_ne_zero _)), roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      roots_X_sub_C]
  have diff : p.derivative = C 6 * ((X - C (-1)) * (X - C 1)) := by
    simp [p, derivative_mul, map_ofNat]; ring
  have hw : univ.val.map w = p.derivative.roots := by
    rw [diff, roots_C_mul _ (by norm_num : (6 : ℂ) ≠ 0),
      roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C, roots_X_sub_C]
    rfl
  obtain ⟨S, nn, row, col, bar⟩ := exists_criticalPoint_majorization p hp z w hz hw
  refine ⟨S, nn, fun j ↦ ?_, bar, ?_⟩
  · convert col j using 1; norm_num
  have bary := congrArg Complex.re (bar 0); have unit := row 0
  norm_num [z, w, Fin.sum_univ_succ] at bary unit; linarith

-- Individual convex-hull membership alone does not guarantee uniform column sums. Both
-- proposed points equal 1, a root, but representing both would leave the -2 column unused.
example (S : Matrix (Fin 2) (Fin 3) ℝ) (row : ∀ i, ∑ j, S i j = 1)
    (col : ∀ j, ∑ i, S i j = 2 / 3) :
    ¬ ∀ i, (1 : ℝ) = ∑ j, S i j * (![1, -2, 1] : Fin 3 → ℝ) j := by
  intro h
  have a := h 0; have b := h 1; have u := row 0; have v := row 1; have c := col 1
  norm_num [Fin.sum_univ_succ] at a b u v c; linarith

end CriticalRootMajorizationTest
