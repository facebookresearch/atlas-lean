/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.DiscreteLaguerre
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace DiscreteLaguerreTest
open Polynomial

-- Consecutive unit gaps are allowed, including at a root of p. The residual is exactly 72(x−1)².
example (x : ℝ) : let p : ℝ[X] := X * (X - C 1) * (X - C 2)
    4 * 3 * p.eval x * (p.eval (x + 1) - 2 * p.eval x + p.eval (x - 1)) ≤
      2 * (p.eval (x + 1) - p.eval (x - 1)) ^ 2 := by
  let p : ℝ[X] := X * (X - C 1) * (X - C 2)
  have roots : p.roots = {0, 1, 2} := by
    rw [show p = _ from rfl, roots_mul (mul_ne_zero (mul_ne_zero X_ne_zero (X_sub_C_ne_zero _))
      (X_sub_C_ne_zero _)), roots_mul (mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)), roots_X,
      roots_X_sub_C, roots_X_sub_C]; rfl
  have d : p.natDegree = 3 := by
    rw [show p = _ from rfl, natDegree_mul (mul_ne_zero X_ne_zero (X_sub_C_ne_zero _))
      (X_sub_C_ne_zero _), natDegree_mul X_ne_zero (X_sub_C_ne_zero _), natDegree_X,
      natDegree_X_sub_C, natDegree_X_sub_C]
  have sp : p.Splits := (Splits.X.mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)
  have h := krasikov_discrete_laguerre p (by omega) sp (by norm_num [roots]) (by
    intro a ha b hb h; simp [roots] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> norm_num at *) x
  simpa only [d, Nat.cast_ofNat, show (3 : ℝ) - 1 = 2 by norm_num] using h

example (x : ℝ) : let f (t : ℝ) := t * (t - 1) * (t - 2)
    2 * (f (x + 1) - f (x - 1)) ^ 2 - 12 * f x * (f (x + 1) - 2 * f x + f (x - 1)) =
      72 * (x - 1) ^ 2 := by dsimp only; ring

-- In degree two the residual is four times the discriminant.
example (a b c x : ℝ) : let f (t : ℝ) := a * t ^ 2 + b * t + c
    (f (x + 1) - f (x - 1)) ^ 2 - 8 * f x * (f (x + 1) - 2 * f x + f (x - 1)) =
      4 * (b ^ 2 - 4 * a * c) := by
  dsimp only; ring

-- Real simple roots alone do not suffice: two of these roots are only 1/4 apart.
example : let f (t : ℝ) := (t + 1) * (t + 3 / 4) * (t - 3 / 4)
    let x : ℝ := -5 / 8
    2 * (f (x + 1) - f (x - 1)) ^ 2 - 12 * f x * (f (x + 1) - 2 * f x + f (x - 1)) =
      -41 / 128 := by norm_num

end DiscreteLaguerreTest
