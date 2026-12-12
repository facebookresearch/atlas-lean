/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.KurtzRootIntervals
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace KurtzRootIntervalsTest
open Polynomial Finset

-- The nonmonic polynomial 2X²+10X+8 has one root in (-8/5,0) and one in (-10,-8/5).
example : let p : ℝ[X] := C 2 * ((X + C 1) * (X + C 4))
    p.Splits ∧ p.roots.Nodup ∧
      ∃ x ∈ p.roots, -(8 / 5) < x ∧ x < 0 ∧ ∃ y ∈ p.roots, -10 < y ∧ y < -(8 / 5) := by
  let p : ℝ[X] := C 2 * ((X + C 1) * (X + C 4))
  have d : p.natDegree = 2 := by
    rw [show p = _ from rfl, natDegree_C_mul (by norm_num : (2 : ℝ) ≠ 0),
      natDegree_mul (X_add_C_ne_zero _) (X_add_C_ne_zero _), natDegree_X_add_C, natDegree_X_add_C]
  have form : p = C 8 + C 10 * X + C 2 * X ^ 2 := by
    apply Polynomial.funext; intro z; simp [p]; ring
  have a : p.coeff 0 = 8 ∧ p.coeff 1 = 10 ∧ p.coeff 2 = 2 := by
    norm_num [form, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
  obtain ⟨sp, nd, x, _, xe, loc⟩ := kurtz_negative_root_intervals p (by omega) (by
    intro j hj; rw [d] at hj; interval_cases j <;> simp [a]) (by
    intro j hj hj'; have : j = 1 := by omega
    subst j; norm_num [a])
  let i : Fin p.natDegree := ⟨0, by omega⟩
  let j : Fin p.natDegree := ⟨1, by omega⟩
  have mem (k) : x k ∈ p.roots := xe ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ k)
  have l := loc i; have r := loc j
  norm_num [i, j, a] at l r
  exact ⟨sp, nd, x i, mem i, l.1, l.2, x j, mem j, r.1, r.2⟩

-- Equality cannot replace the strict hypothesis in every degree: (X+1)² has a double root.
example : let p := (X + C (1 : ℝ)) ^ 2
    p.coeff 1 ^ 2 = 4 * p.coeff 0 * p.coeff 2 ∧ ¬p.roots.Nodup := by
  have e : (X + C (1 : ℝ)) ^ 2 = X ^ 2 + C 2 * X + C 1 := by
    apply Polynomial.funext; intro z; simp; ring
  dsimp only; constructor
  · rw [e]; simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; norm_num
  · rw [roots_pow, roots_X_add_C]; simp [two_nsmul, Multiset.singleton_add]

end KurtzRootIntervalsTest
