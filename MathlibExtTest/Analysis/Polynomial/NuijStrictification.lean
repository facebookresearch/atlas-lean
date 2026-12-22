/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.NuijStrictification
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace NuijStrictificationTest
open Polynomial

-- With s=−1 the triple root at 2 becomes double, and the new root at 5 is simple.
example : let p : ℝ[X] := (X - C 2) ^ 3
    let q := nuijStep (-1) p
    q.rootMultiplicity 2 = 2 ∧ q.rootMultiplicity 5 = 1 ∧ ¬q.roots.Nodup ∧
      ((nuijStep (-1))^[2] p).roots.Nodup := by
  let p : ℝ[X] := (X - C 2) ^ 3; let q := nuijStep (-1) p
  have d : p.natDegree = 3 := by simp [p]
  have rr : p.Splits := (Splits.X_sub_C _).pow _
  have step := nuijStep_splits_multiplicity p (by omega) rr (s := -1) (by norm_num)
  have form : q = (X - C 2) ^ 2 * (X - C 5) := by
    apply Polynomial.funext; intro x; simp [q, nuijStep, p, derivative_pow]; ring
  have two : q.rootMultiplicity 2 = 2 := by
    rw [step.2.2.1 2 (by simp [p, roots_pow, roots_X_sub_C])]
    simp [p, rootMultiplicity_X_sub_C_pow]
  have five : q.rootMultiplicity 5 = 1 := by
    apply step.2.2.2
    · change (5 : ℝ) ∈ q.roots; rw [form]; simp [roots_mul, X_sub_C_ne_zero, roots_X_sub_C]
    · norm_num [p, roots_pow, roots_X_sub_C]
  have strict := (nuijStep_iterate_strict p (by omega) rr (s := -1) (by norm_num)).2.2
  rw [d] at strict
  refine ⟨two, five, ?_, strict⟩; intro dup
  have le := (Multiset.nodup_iff_count_le_one.mp dup) 2; rw [count_roots] at le
  change q.rootMultiplicity 2 ≤ 1 at le; omega

-- A linear polynomial already has simple roots, so the asserted iterate takes zero steps.
example : ((nuijStep 3)^[0] (X - C (7 : ℝ))).roots.Nodup := by
  simpa only [natDegree_X_sub_C] using
    (nuijStep_iterate_strict (X - C (7 : ℝ)) (by simp) (Splits.X_sub_C _)
      (s := 3) (by norm_num)).2.2

-- One root is in the old gap (0,3), and the remaining one is on the exterior side.
example : (nuijStep 2 (X * (X - C (3 : ℝ)))).roots = {-3, 2} := by
  have eq : nuijStep 2 (X * (X - C (3 : ℝ))) = (X - C (-3)) * (X - C 2) := by
    apply Polynomial.funext; intro x; simp [nuijStep, derivative_mul]; ring
  rw [eq, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C,
    roots_X_sub_C]; rfl

end NuijStrictificationTest
